(** Representation of the values: a place (variable, field, result...) contains raw
    machine integers if nothing else goes there. *)

type kind =
  | Word    (** a value *)
  | Raw of Prim.kind (** a raw integer *)
  | Mixed   (** a value or a raw integer of any type, that needs two registers *)

(** What a small field contains. *)
type small =
  | Number of Prim.kind   (** always of this type *)
  | Atoms  of int         (** index of a constructor without argument, in some bits *)

let bits = function Number k -> k.bits | Atoms n -> n

open Ir

(** Places of the program. *)
type place =
  | Var_   of int                 (** variable *)
  | Glob_  of string
  | Result of int
  (** of the function with this argument, or value given to this continuation *)
  | Field  of Flow.t * string     (** of a record, or a constructor *)
  | Elem   of int                 (** elements of the arrays built or used here *)
  | Index  of int                 (** and their indexes *)
  | Other  of int

(** Elements of the arrays that a part of the program may use. *)
type elements =
  | Values
  | Numbers of Prim.kind
  | Small   of int   (** constructors without argument, on some bits *)
  | Dynamic          (** the header of the array says what it contains *)

type array =
  { elements : elements
  ; first    : bool  (** is the first index in the block ? Otherwise this is 0 *)
  ; major    : bool
  (** Is it always in the major heap? Several threads may write in its parts, so it must not
      move. *)
  ; boxed    : bool  (** are there integers in blocks, among the values ? *)
  ; index    : Prim.kind option
  (** Type of the indexes, if we know it. This is always in the header. *) }

type t =
  { field  : Flow.t -> string -> kind
  ; small  : Flow.t -> string -> small option  (** may this field be small ? *)
  ; numbers : Flow.t -> string -> Prim.kind list (** integers of this field *)
  ; array  : int -> array
  ; var    : var -> kind
  ; glob   : glob -> kind
  ; arg    : Flow.t -> kind   (** to pass the argument of a function, or application *)
  ; result : Flow.t -> kind   (** to return the result, after this argument *)
  ; value  : Flow.t -> kind   (** what the result of an application may be *)
  ; inner  : lam -> kind      (** the same for this function *) }

(** The kind for several places, if there is something in them. *)
let join a b = match (a, b) with
  | (None, c) | (c, None)      -> c
  | (Some a, Some b) when a = b -> Some a
  | _                          -> Some Mixed

let get = function Some k -> k | None -> Word

(** Last calls of a term, and is the result sometimes given by the runtime ? *)
let rec ends t = match t with
  | Appl(_,args)    -> ([fst (List.nth args (List.length args - 1))], false)
  | Let(_,_,t)      -> ends t
  | Case(_,_,bs)    ->
     let l = List.map (fun (_,_,t) -> ends t) bs in
     (List.concat_map fst l, List.exists snd l)
  | Save _ | Delm _ -> ([], true)
  | _               -> ([], false)

(** All the functions of an application must agree on the representation of the argument
    and of the result. For the result, a function also agrees with the ones that it calls
    at the end, because they use its frame. *)
let conventions info calls kind =
  let agree links place boxed =
    let repr = components links in
    let (kinds, words) = (Hashtbl.create 101, Hashtbl.create 101) in
    let find k = Option.join (Hashtbl.find_opt kinds k) in
    let fn k l =
      let k = repr k in
      Hashtbl.replace kinds k (join (find k) (kind (place l)));
      if boxed l then Hashtbl.replace words k ()
    in
    Hashtbl.iter fn info.lams;
    fun k -> let k = repr k in if Hashtbl.mem words k then Word else get (find k)
  in
  let called = List.concat_map (fun a ->
    List.map (fun l -> (a, l.node)) (calls.funs a)) (nodes info.apps) in
  let last = Hashtbl.fold (fun k l links ->
    List.map (fun a -> (k,a)) (fst (ends l.body)) @ links) info.lams [] in
  let lazy_ l = l.laz <> NoLz in
  (agree called (fun l -> Var_ l.arg.id) lazy_,
   agree (last @ called) (fun l -> Result l.arg.id)
     (fun l -> lazy_ l || snd (ends l.body)))

(** Number of bits for the numbers from 0 to [n], which is a power of 2. *)
let width n =
  let rec fn b = if n lsr b = 0 then b else fn (2 * b) in fn 1

let compute info calls links =
  (* the number of each place *)
  let places = Hashtbl.create 1001 in
  let place p = match Hashtbl.find_opt places p with
    | Some i -> i
    | None   -> let i = Hashtbl.length places in Hashtbl.add places p i; i
  in
  let next = Hashtbl.create 1001 in
  let flow p q = Hashtbl.add next (place p) (place q) in
  (* the fields used by the same projection have the same representation *)
  let same p q = flow p q; flow q p in
  let numbers = ref [] and others = ref [] and atoms = ref [] in
  let nonzero = ref [] in
  let number p k = numbers := (k,p) :: !numbers in
  let other p = others := p :: !others in
  let fresh () = Other (new_id ()) in
  let link (k, u) = match (k, u) with
    | (Flow.Rec _    , Flow.Prj(_,l)) -> same (Field(k,l)) (Field(u,l))
    | (Flow.Con(_,c) , Flow.Cas _   ) -> same (Field(k,c)) (Field(u,c))
    | _                               -> ()
  in
  List.iter link links;
  (* where each array is built and used *)
  let built = ref [] and used = ref [] and sized = ref [] in
  let firsts = ref [] and maps = ref [] and cuts = ref [] and writes = ref [] in
  let labels = Hashtbl.create 101 in
  let add (k,l) live = match k with
    | Flow.Rec _ when live -> Hashtbl.add labels (k, Layout.field info.layout k l) l
    | _                    -> ()
  in
  Hashtbl.iter add info.live.parts;
  (* [p] is the place where the value, or the result of the term, goes *)
  let rec valu p v = match v with
    | Var x     -> flow (Var_ x.id) p
    | Glob g    -> flow (Glob_ g.gname) p
    | Num(k,n)  -> number p k; if n <> 0L then nonzero := p :: !nonzero
    | Unit      -> ()                               (* dead, or never read *)
    | Lam l     -> other p; term (Result l.arg.id) l.body
    | Con(_,n,None) -> atoms := (n,p) :: !atoms
    | Con(k,_,v) ->
       let c = match k with Flow.Con(_,c) -> c | _ -> assert false in
       other p; Option.iter (valu (Field(k,c))) v
    | Rec(k,fs) ->
       other p; List.iter (fun (i,v) -> valu (Field(k, Hashtbl.find labels (k,i))) v) fs
    | Tab(i,k,n,l) ->
       number (Index i) k;
       if l <> [] then (let q = fresh () in valu q (Num(k,n)); firsts := (i,q) :: !firsts);
       other p; built := (i,p) :: !built; List.iter (valu (Elem i)) l
  (* The field [l] goes to [p]. If its type is known, it is only an integer there. *)
  and field k l p = match Annots.number info.annots l k with
    | Some n -> number p n; nonzero := p :: !nonzero
    | None   -> flow (Field(k,l)) p
  and array p i kd o vs k =
    let build () = other p; built := (i,p) :: !built in
    let use ?(uses=used) v = let q = fresh () in uses := (i,q) :: !uses; valu q v in
    let call arg res =
      List.iter (fun (l : lam) -> arg (Var_ l.arg.id); flow (Result l.arg.id) res)
        (calls.funs k)
    in
    if Prim.(List.mem o [Make; Init; New]) then number (Index i) kd;
    match ((o : Prim.array_op), vs) with
    | (Make, [lo;_;x])  ->
       let q = fresh () in valu q lo; firsts := (i,q) :: !firsts;
       build (); valu (Elem i) x
    | (Init, [lo;_;f])  ->
       let q = fresh () in valu q lo; firsts := (i,q) :: !firsts;
       build (); valu (fresh ()) f; call (fun p -> number p kd; nonzero := p :: !nonzero) (Elem i)
    | (New, [t;lo;_])   ->
       let q = fresh () in valu q lo; firsts := (i,q) :: !firsts; use t; build ()
    | ((Min | Max), [t]) -> use ~uses:sized t; flow (Index i) p; nonzero := p :: !nonzero
    | (Get, t::_) -> use t; flow (Elem i) p
    | ((Left | Right), t::_) -> cuts := i :: !cuts; use t; build ()
    | (Join, [t;u;lo;_;_]) ->
       let q = fresh () in valu q lo; firsts := (i,q) :: !firsts;
       cuts := i :: !cuts; use t; use u; build ()
    | (Whole, [t;lo;_]) ->
       let q = fresh () in valu q lo; firsts := (i,q) :: !firsts;
       cuts := i :: !cuts; use t; build ()
    | (Modify, [t])     -> build (); use t
    | ((Set | Set_part), [t;_;x]) ->
       if o = Set_part then writes := i :: !writes; build (); use t; valu (Elem i) x
    | (Map, [f;t])      ->
       (* the numbers of the new array are the opposite *)
       other p; built := (-i,p) :: !built; maps := (i,-i) :: !maps;
       same (Index i) (Index (-i));
       use t; valu (fresh ()) f; call (fun p -> flow (Elem i) p) (Elem (-i))
    | (In, t::_::bools) -> use t; List.iter (valu p) bools
    | _                 -> assert false
  and term p t = match t with
    | Valu v       -> valu p v
    | Arr(i,kd,o,vs,k) -> array p i kd o vs k
    | Let(x,t,u)   -> term (Var_ x.id) t; term p u
    | Fix(x,v)     -> valu (Var_ x.id) v; flow (Var_ x.id) p
    | Appl(t,args) ->
       let arg _ (k,u) =
         let q = fresh () and r = fresh () in
         term q u;
         List.iter (fun l -> flow q (Var_ (l : lam).arg.id); flow (Result l.arg.id) r)
           (calls.funs k);
         r
       in
       term (fresh ()) t;
       flow (List.fold_left arg p args) p
    | Save l       ->
       other (Var_ (l : lam).arg.id);
       flow (Result l.arg.id) p; term (Result l.arg.id) l.body
    | Delm l       -> flow (Result l.arg.id) p; term (Result l.arg.id) l.body
    | Rest(x,t)    -> term (Result x.id) t
    | Proj(k,v,l)  -> valu (fresh ()) v; field k l p
    | Case(k,v,bs) ->
       let branch (c,y,t) =
         field k c (Var_ y.id);
         term p t
       in
       valu (fresh ()) v; List.iter branch bs
    | Ext(e,vs)             ->
       let arg (a : Prim.argument) (i,v) = match a with
         | Table (k,_) -> let q = fresh () in used := (i,q) :: !used; valu q v; number (Elem i) k
         | Number _    -> ()
       in
       List.iter2 arg e.args vs;
       number p (Prim.result Prim.u64 (Prim.Extern e)); nonzero := p :: !nonzero
    | Oper(k,o,_,None)      -> number p (Prim.result k o); nonzero := p :: !nonzero
    | Oper(_,_,_,Some(t,f)) -> valu p t; valu p f
    | Clock(z,s)
    | Nat(_,z,s)           ->
       valu p z; valu p s;
       (* the runtime puts the other numbers in the field of the successor *)
       (match s with
        | Con(Flow.Con(_,c) as k,_,Some _) -> other (Field(k,c))
        | _                                -> ())
    | Prnt _ | Fail _      -> ()
  in
  List.iter (fun g -> term (Glob_ g.gname) g.gterm) !(info.defs);
  (* [arrays] contains the links between the constructions and the uses of the arrays that are
     already known. The ones of [bounds] are for the uses that do not read the elements. *)
  let rec solve arrays bounds =
    let reach ps =
      let ps = List.rev_map place ps in
      let seen = Bytes.make (Hashtbl.length places) '\000' in
      let rec fn l = match l with
        | []                                     -> ()
        | p::l when Bytes.get seen p <> '\000'   -> fn l
        | p::l                                   ->
           Bytes.set seen p '\001';
           fn (List.rev_append (Hashtbl.find_all next p) l)
      in
      fn ps;
      fun p -> match Hashtbl.find_opt places p with
        | Some i -> i < Bytes.length seen && Bytes.get seen i <> '\000'
        | None   -> false
    in
    (* the places reached by the numbers of each type, and by each constructor *)
    let group l =
      let keys = List.sort_uniq compare (List.map fst l) in
      List.map (fun k ->
        (k, reach (List.filter_map (fun (k',p) -> if k = k' then Some p else None) l))) keys
    in
    let (numbers, atoms, block) = (group !numbers, group !atoms, reach !others) in
    let keys l p = List.filter_map (fun (k,f) -> if f p then Some k else None) l in
    let other p = block p || List.exists (fun (_,f) -> f p) atoms in
    let small k l =
      let p = Field(k,l) in
      if block p then None else
        match (keys numbers p, keys atoms p) with
        | ([k], [])     -> Some (Number k)
        | ([] , n::ns)  -> Some (Atoms (width (List.fold_left max n ns)))
        | _             -> None
    in
    let kind p = match (keys numbers p, other p) with
      | ([k], false) -> Some (Raw k)
      | ([] , true ) -> Some Word
      | ([] , false) -> None
      | _            -> Some Mixed
    in
    let built = group !built in
    let news used known =
      let known = Hashtbl.of_seq (Seq.map (fun l -> (l, ())) (List.to_seq known)) in
      List.concat_map (fun (i,here) ->
        List.filter_map (fun (j,q) ->
          if i <> j && here q && not (Hashtbl.mem known (i,j)) then Some (i,j) else None) used) built
    in
    let new_arrays = news !used arrays and new_bounds = news !sized (arrays @ bounds) in
    if new_arrays <> [] || new_bounds <> [] then
      begin
        List.iter (fun (i,j) -> same (Elem i) (Elem j)) new_arrays;
        List.iter (fun (i,j) -> same (Index i) (Index j)) (new_arrays @ new_bounds);
        solve (new_arrays @ arrays) (new_bounds @ bounds)
      end
    else
    let array =
      let nonzero = reach !nonzero in
      let index = components (!maps @ arrays) in
      (* the arrays whose bounds are read in the same way *)
      let layout = components (!maps @ arrays @ bounds) in
      let cuts = List.map index !cuts and writes = List.map index !writes in
      let first = List.filter_map (fun (i,q) -> if nonzero q then Some (layout i) else None)
                    !firsts in
      fun i ->
        let cut = List.mem (index i) cuts in
        let elements =
          match (kind (Elem i), keys numbers (Elem i), keys atoms (Elem i)) with
          | (Some (Raw k), _, _)                          -> Numbers k
          | (Some Mixed, _, _) when not cut               -> Dynamic
          | (Some Mixed, _, _)                             -> Values
          | (_, _, (_::_ as ns)) when not (block (Elem i)) ->
             Small (width (List.fold_left max 0 ns))
          | _                                             -> Values
        in
        let index_kind = match kind (Index i) with Some (Raw k) -> Some k | _ -> None in
        { elements; first = List.mem (layout i) first
        ; major = cut && List.mem (index i) writes
        ; boxed = cut && kind (Elem i) = Some Mixed; index = index_kind }
    in
    let (arg, result) = conventions info calls kind in
    let inner (l : lam) = kind (Result l.arg.id) in
    { field = (fun k l -> get (kind (Field(k,l)))); small; array
    ; numbers = (fun k l -> keys numbers (Field(k,l)))
    ; var = (fun x -> get (kind (Var_ x.id)))
    ; glob = (fun g -> get (kind (Glob_ g.gname)))
    ; arg; result
    ; value = (fun a ->
        get (List.fold_left (fun k l -> join k (inner l)) None (calls.funs a)))
    ; inner = (fun l -> get (inner l)) }
  in
  solve [] []

(** {5 Positions in the blocks: values, words for both kinds, and raw integers} *)

type position =
  | At_value of int
  | At_mixed of int * int * mixed  (** with the position in the mask of the header *)
  | At_raw   of int * Prim.kind
  | At_small of int * small   (** first bit in the header *)
  | At_packed of packed

(** The type of the integers of a field with both kinds. *)
and mixed =
  | Always    of Prim.kind
  | In_header of int       (** 3 bits of the header, from this one *)

(** A field with both kinds, in the header if it is small enough, and in a word otherwise.
    The words of these fields are after the values, only for the fields that need one. *)
and packed =
  { rank : int                (** among the fields of this sort *)
  ; bit  : int                (** in the header: 4 bits for the representation *)
  ; room : int                (** number of bits that follow for the field *)
  ; nb   : int                (** number of values in the block *) }

(** Number of an integer type, on 3 bits. *)
let code (k : Prim.kind) =
  2 * (match k.bits with 8 -> 0 | 16 -> 1 | 32 -> 2 | _ -> 3) + (if k.signed then 1 else 0)

type read =
  | At         of position
  | Dyn_values of int      (** modulo the number of values *)
  | Dyn_raws   of int * Prim.kind  (** modulo the number of raw integers, after the values *)

type blocks =
  { sizes    : Flow.t -> int * int      (** of a record: values, other words *)
  ; position : Flow.t -> int -> position
  (** of a field of a record, from its position in [info.layout] *)
  ; read     : Flow.t -> read           (** by a projection *)
  ; arg      : Flow.t -> string -> (int * int) * position
  (** size and position for the argument of a constructor *) }

(** Size of the mask. *)
let max_mixed = 8

(** A block has at least a word, for the lists of free blocks of the GC. *)
let word_size s = if s = (0,0) then (0,1) else s

(** Bits of the header for the program. *)
let header_bits = 32

(** Positions of the small fields, the largest first. All the records that are linked by
    projections agree. Their first bits are for the index of the constructor, if needed. *)
let small_fields links repr wide index =
  let links = List.filter (function (Flow.Rec _, Flow.Prj _) -> true | _ -> false) links in
  let repr_of = components links in
  let start = Hashtbl.create 101 and fields = Hashtbl.create 101 in
  let add (k, u) =
    let r = repr_of k in
    if index k > 0 then Hashtbl.replace start r (index k);
    match u with
    | Flow.Prj(_,l) when not (List.mem l wide) ->
       (match repr.small k l with
        | Some s when not (List.mem (l,s) (Hashtbl.find_all fields r)) ->
           Hashtbl.add fields r (l,s)
        | _ -> ())
    | _ -> ()
  in
  List.iter add links;
  let res = Hashtbl.create 101 in
  let place r =
    let l = List.sort_uniq compare (Hashtbl.find_all fields r) in
    let l = List.stable_sort (fun (_,s) (_,t) -> compare (bits t) (bits s)) l in
    let free = header_bits - (try Hashtbl.find start r with Not_found -> 0) in
    (* a label may have several types, for records that do not have the same one *)
    let several l0 = List.length (List.filter (fun (l',_) -> l' = l0) l) > 1 in
    let fn free (l,s) =
      if bits s > free || several l then free else
        (Hashtbl.add res (r,l) (At_small (header_bits - free, s)); free - bits s)
    in
    ignore (List.fold_left fn free l)
  in
  List.iter place (List.sort_uniq compare (List.of_seq (Hashtbl.to_seq_keys fields)));
  (* number of free bits, after the ones that are used *)
  let used k =
    let r = repr_of k in
    let end_ = function At_small(i,s) -> i + bits s | _ -> 0 in
    Hashtbl.fold (fun (r',_) p n -> if r = r' then max n (end_ p) else n) res
      (try Hashtbl.find start r with Not_found -> 0)
  in
  (* another record, linked by another label, may have a field with this name and a large type *)
  let small k l = match Hashtbl.find_opt res (repr_of k, l) with
    | Some (At_small(_,s)) as p when repr.small k l = Some s -> p
    | _                                                      -> None
  in
  (repr_of, used, small)

(** The records with one or two fields of both kinds, the same ones for all the records
    linked by projections, and no other raw integer. *)
let packed_fields links repr repr_of used field sizes =
  let recs = Hashtbl.create 101 in
  let add (k, u) = match (k, u) with
    | (Flow.Rec _, Flow.Prj(_,l)) -> if not (List.mem l (Hashtbl.find_all recs k)) then
                                       Hashtbl.add recs k l
    | _                           -> ()
  in
  List.iter add links;
  let groups = Hashtbl.create 101 in
  let bad = Hashtbl.create 101 in
  let add k =
    let r = repr_of k and ls = Hashtbl.find_all recs k in
    let mixed = List.sort compare (List.filter (fun l -> field k l = Mixed) ls) in
    let desc = (mixed, sizes k) in
    let is_raw l = match field k l with Raw _ -> true | _ -> false in
    let room = if mixed = [] then 0 else
                 (header_bits - used k) / List.length mixed - 4 in
    let small l = List.exists (fun (n : Prim.kind) -> n.bits <= room) (repr.numbers k l) in
    if List.exists is_raw ls || room < 8 || List.length mixed > 2
       || not (List.exists small mixed)
       || (match Hashtbl.find_opt groups r with Some (d,_,_) -> d <> desc | None -> false)
    then Hashtbl.replace bad r ()
    else Hashtbl.replace groups r (desc, used k, room)
  in
  List.iter add (nodes recs);
  fun k l ->
    let r = repr_of k in
    match Hashtbl.find_opt groups r with
    | Some ((mixed, nb), used, room) when not (Hashtbl.mem bad r) && List.mem l mixed ->
       let rec rank i = function
         | []    -> assert false
         | m::ls -> if m = l then i else rank (i+1) ls
       in
       let rank = rank 0 mixed in
       Some { rank; bit = used + rank * (room + 4); room; nb }
    | _ -> None

(** The fields in [wide] are not small, and their integers are in blocks if the kind is
    not always the same: these fields can be changed, and their position may depend on
    the record. [index] is the number of bits for the index of the constructor. *)
let rec blocks info links repr index wide =
  let (repr_of, used, small) = small_fields links repr wide index in
  (* the types of the integers that a projection may read *)
  let types = Hashtbl.create 101 in
  List.iter (fun (k, u) -> match (k, u) with
    | (Flow.Rec _, Flow.Prj(_,l)) ->
       (match repr.field k l with
        | Raw n when not (List.mem n (Hashtbl.find_all types u)) -> Hashtbl.add types u n
        | _                                                      -> ())
    | _                           -> ()) links;
  let several = Hashtbl.create 101 in
  List.iter (fun (_, u) -> match (u, Hashtbl.find_all types u) with
    | (Flow.Prj(_,l), _::_::_) -> Hashtbl.replace several l ()
    | _                        -> ()) links;
  let field k l = match repr.field k l with
    | Raw _ | Mixed as kind when kind = Mixed || Hashtbl.mem several l -> if List.mem l wide then Word else Mixed
    | kind                                                             -> kind
  in
  let part kind =
    let test (k, u) = match (k, u) with
      | (Flow.Rec _, Flow.Prj(_,l)) -> small k l = None && kind (field k l)
      | _                           -> false
    in
    Layout.compute (List.filter test links)
  in
  let values = part (fun k -> k = Word) and mixed = part (fun k -> k = Mixed) in
  let raws = part (function Raw _ -> true | _ -> false) in
  let size (p : Layout.t) k = try Hashtbl.find p.sizes k with Not_found -> 0 in
  let size_field k l = if small k l = None then field k l else Word in
  let packed = packed_fields links repr repr_of used size_field (size values) in
  (* the type of the integers of a field does not depend on the record, or is in the header *)
  let numbers = Hashtbl.create 101 in
  let add (k, u) = match (k, u) with
    | (Flow.Rec _, Flow.Prj(_,l)) -> List.iter (fun n -> if not (List.mem n (Hashtbl.find_all numbers l)) then
                                                           Hashtbl.add numbers l n) (repr.numbers k l)
    | _                           -> ()
  in
  List.iter add links;
  let type_of l first i = match Hashtbl.find_all numbers l with [n] -> Always n | _ -> In_header (first + 3 * i) in
  let position k l =
    let nb = size values k in
    match (small k l, field k l) with
    | (Some p, _    ) -> p
    | (None  , Word ) -> At_value (Layout.field values k l)
    | (None  , Mixed) ->
       (match packed k l with
        | Some p -> At_packed p
        | None   -> let i = Layout.field mixed k l in At_mixed (nb + i, i, type_of l (used k) i))
    | (None  , Raw n) -> At_raw (nb + size mixed k + Layout.field raws k l, n)
  in
  let positions = Hashtbl.create 101 in
  let add (k,l) live = match k with
    | Flow.Rec _ when live ->
       Hashtbl.replace positions (k, Layout.field info.layout k l) (position k l)
    | _                    -> ()
  in
  Hashtbl.iter add info.live.parts;
  let read = Hashtbl.create 101 in
  let bad = ref [] in
  let labels k = List.filter_map (function
    | (r, Flow.Prj(_,l)) when r = k && field k l = Mixed -> Some l
    | _                                                  -> None) links in
  let add (k, u) = match (k, u) with
    | (Flow.Rec _, Flow.Prj(_,l)) ->
       let p = position k l in
       (match Hashtbl.find_opt read u with
        | None                    -> Hashtbl.replace read u (At p)
        | Some (At q) when q <> p ->
           Hashtbl.replace read u (match p with
             | At_value _ -> Dyn_values (Layout.M.find l values.labels)
             | At_raw(_,n) -> Dyn_raws (Layout.M.find l raws.labels, n)
             | At_mixed _ | At_small _ | At_packed _ -> Dyn_raws(0, Prim.u64))   (* and [bad], below *)
        | _                       -> ());
       if size mixed k > max_mixed || (used k + 3 * size mixed k > header_bits && packed k l = None) then bad := labels k @ !bad
    | _                           -> ()
  in
  List.iter add links;
  let check (k, u) = match (k, u) with
    | (Flow.Rec _, Flow.Prj(_,l)) ->
       (match Hashtbl.find read u with
        | Dyn_values _ when field k l = Mixed -> bad := l :: !bad
        | Dyn_raws _                          ->
           bad := (if field k l = Mixed then [l] else labels k) @ !bad
        | _                                   -> ())
    | _                           -> ()
  in
  List.iter check links;
  if !bad <> [] then blocks info links repr index (!bad @ wide) else
  let arg k c = match (repr.small k c, repr.field k c) with
    | (Some s, _) when index k + bits s <= header_bits ->
       (word_size (0,0), At_small (index k, s))
    | (_, Word)  -> ((1,0), At_value 0)
    | (_, Mixed) -> ((0,1), At_mixed(0, 0, match repr.numbers k c with [n] -> Always n | _ -> In_header (index k)))
    | (_, Raw n) -> ((0,1), At_raw(0,n))
  in
  { sizes = (fun k -> word_size (size values k, size mixed k + size raws k)); arg
  ; position = (fun k i -> Hashtbl.find positions (k,i))
  ; read = Hashtbl.find read }

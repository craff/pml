(** Representation of the values: a place (variable, field, result...) contains raw
    machine integers if nothing else goes there. *)

type kind =
  | Word    (** a value *)
  | Raw     (** a raw integer *)
  | Mixed   (** a value or a raw integer, that needs two registers *)

open Ir

(** Places of the program. *)
type place =
  | Var_   of int                 (** variable *)
  | Glob_  of string
  | Result of int
  (** of the function with this argument, or value given to this continuation *)
  | Field  of Flow.t * string     (** of a record, or a constructor *)
  | Other  of int

type t =
  { field  : Flow.t -> string -> kind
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

let compute : info -> calls -> (Flow.t * Flow.t) list -> t =
  fun info calls links ->
  let next = Hashtbl.create 1001 in
  let flow p q = Hashtbl.add next p q in
  (* the fields used by the same projection have the same representation *)
  let same p q = flow p q; flow q p in
  let numbers = ref [] and others = ref [] in
  let number p = numbers := p :: !numbers in
  let other p = others := p :: !others in
  let fresh () = Other (new_id ()) in
  let link (k, u) = match (k, u) with
    | (Flow.Rec _    , Flow.Prj(_,l)) -> same (Field(k,l)) (Field(u,l))
    | (Flow.Con(_,c) , Flow.Cas _   ) -> same (Field(k,c)) (Field(u,c))
    | _                               -> ()
  in
  List.iter link links;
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
    | Num _     -> number p
    | Unit      -> ()                               (* dead, or never read *)
    | Lam l     -> other p; term (Result l.arg.id) l.body
    | Con(k,_,v) ->
       let c = match k with Flow.Con(_,c) -> c | _ -> assert false in
       other p; Option.iter (valu (Field(k,c))) v
    | Rec(k,fs) ->
       other p; List.iter (fun (i,v) -> valu (Field(k, Hashtbl.find labels (k,i))) v) fs
  and term p t = match t with
    | Valu v       -> valu p v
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
    | Proj(k,v,l)  -> valu (fresh ()) v; flow (Field(k,l)) p
    | Case(k,v,bs) ->
       let branch (c,y,t) =
         flow (Field(k,c)) (Var_ y.id);
         term p t
       in
       valu (fresh ()) v; List.iter branch bs
    | Oper(_,_,_,None)      -> number p
    | Oper(_,_,_,Some(t,f)) -> valu p t; valu p f
    | Clock(z,s)
    | Nat(_,z,s)           -> valu p z; valu p s
    | Prnt _ | Fail _      -> ()
  in
  List.iter (fun g -> term (Glob_ g.gname) g.gterm) !(info.defs);
  let reach ps =
    let seen = Hashtbl.create 1001 in
    let rec fn l = match l with
      | []                            -> ()
      | p::l when Hashtbl.mem seen p  -> fn l
      | p::l                          ->
         Hashtbl.add seen p ();
         fn (List.rev_append (Hashtbl.find_all next p) l)
    in
    fn ps; Hashtbl.mem seen
  in
  let (number, other) = (reach !numbers, reach !others) in
  let kind p = match (number p, other p) with
    | (true , true ) -> Some Mixed
    | (true , false) -> Some Raw
    | (false, true ) -> Some Word
    | (false, false) -> None
  in
  let (arg, result) = conventions info calls kind in
  let inner (l : lam) = kind (Result l.arg.id) in
  { field = (fun k l -> get (kind (Field(k,l))))
  ; var = (fun x -> get (kind (Var_ x.id)))
  ; glob = (fun g -> get (kind (Glob_ g.gname)))
  ; arg; result
  ; value = (fun a ->
      get (List.fold_left (fun k l -> join k (inner l)) None (calls.funs a)))
  ; inner = (fun l -> get (inner l)) }

(** {5 Positions in the blocks: values, words for both kinds, and raw integers} *)

type position =
  | At_value of int
  | At_mixed of int * int  (** with the position in the mask of the header *)
  | At_raw   of int

type read =
  | At         of position
  | Dyn_values of int      (** modulo the number of values *)
  | Dyn_raws   of int      (** modulo the number of raw integers, after the values *)

type blocks =
  { sizes    : Flow.t -> int * int      (** of a record: values, other words *)
  ; position : Flow.t -> int -> position
  (** of a field of a record, from its position in [info.layout] *)
  ; read     : Flow.t -> read           (** by a projection *) }

(** Size of the mask. *)
let max_mixed = 8

(** The integers of the fields in [boxed] are in blocks: the ones with both kinds need a
    position that does not depend on the record. *)
let rec blocks info links repr boxed =
  let field k l = match repr.field k l with
    | Mixed when List.mem l boxed -> Word
    | kind                        -> kind
  in
  let part kind =
    let test (k, u) = match (k, u) with
      | (Flow.Rec _, Flow.Prj(_,l)) -> field k l = kind
      | _                           -> false
    in
    Layout.compute (List.filter test links)
  in
  let (values, mixed, raws) = (part Word, part Mixed, part Raw) in
  let size (p : Layout.t) k = try Hashtbl.find p.sizes k with Not_found -> 0 in
  let position k l =
    let nb = size values k in
    match field k l with
    | Word  -> At_value (Layout.field values k l)
    | Mixed -> let i = Layout.field mixed k l in At_mixed (nb + i, i)
    | Raw   -> At_raw (nb + size mixed k + Layout.field raws k l)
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
             | At_raw _   -> Dyn_raws (Layout.M.find l raws.labels)
             | At_mixed _ -> Dyn_raws 0)
        | _                       -> ());
       if size mixed k > max_mixed then bad := labels k @ !bad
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
  if !bad <> [] then blocks info links repr (!bad @ boxed) else
  { sizes = (fun k -> (size values k, size mixed k + size raws k))
  ; position = (fun k i -> Hashtbl.find positions (k,i))
  ; read = Hashtbl.find read }

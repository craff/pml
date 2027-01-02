(** Which constructions of records can be written in the block of an older one ? The
    fields that change must not be read after the construction.

    The time of an instruction is the list of the calls that lead to it, with their
    positions in their functions, and its own position. The lexicographic order on these
    times is the order of the execution. If an old record is still read after the
    construction, the times of these two instructions have a first difference: a variable
    that contains the record has two uses, one that leads to the construction, and one that
    leads to the projection. So we only have to compare the uses of a variable in the
    execution of a function, and to propagate this information along the flow.

    TEMPORAL.md explains this analysis, and compares it to other works. These times are the
    computation addresses of Wand and Clinger, "Set constraints for destructive array update
    optimization" (JFP 2001). The closest analysis is in Dimoulas and Wand, "The higher-order
    aggregate update problem" (VMCAI 2009). *)

open Ast
open Ir

module S = Set.Make(String)
module M = Map.Make(String)
module I = Map.Make(Int)

(** A block for a record: its size with the number of raw integers, and the index of the constructor written in its
    header, if this index is used. *)
type block = { size : int * int; index : int option }

type shape =
  | Nothing
  | Block of block
  | Other

let join a b = match (a, b) with
  | (Nothing, c) | (c, Nothing) -> c
  | _                           -> if a = b then a else Other

(** Why is a field read too late ? The use of a variable that leads to the
    construction, and the one that leads to the projection. *)
type why = Flow.loc * Flow.loc

(** The values of a variable, of a field, or of the result of a function. *)
type point =
  { mutable uses   : use list    (** in the function that binds the variable *)
  ; mutable next   : point list  (** where a field or a result goes *)
  ; mutable inside : point list  (** fields of the blocks built here *)
  ; mutable born   : int
  ; mutable origin : origin option (** field of a variable of the same function *)
  ; mutable shape  : shape
  (* fields read from this point, during the use that leads to it, or later *)
  ; mutable now    : S.t
  ; mutable later  : S.t
  (* fields read during this use, whose value may be examined later *)
  ; mutable kept   : S.t
  (* fields read elsewhere after we get the value, and those read elsewhere before but
     whose value may still be examined *)
  ; mutable late   : why M.t
  ; mutable others : S.t
  ; mutable name   : bool (** a variable of a function: another name for a value *)
  ; mutable shared : string option (** we know nothing, for this reason *)
  ; mutable round  : int           (** last round of [propagate] where [late], [others], [shared] or [shape] changed *) }

and origin =
  { parent : point
  ; field  : string
  ; read   : use          (** of the parent *)
  ; from   : point list }

(** The uses are ordered by [at], if they are not in distinct branches. *)
and use =
  { fn      : fn           (** where it is *)
  ; at      : int
  ; branch  : (int * int) list
  ; loc     : Flow.loc
  ; reads   : (string * point list * point) list
  (** projections: field, origin and destination of its value *)
  ; writes  : (point * (string -> bool)) option
  (** result of a construction in the same block, and the fields that do not change *)
  ; call    : bool         (** the targets are the arguments of functions *)
  ; part    : part option  (** the targets are only a part of the array *)
  ; task    : bool         (** the targets are the variables of a task: see [thread] *)
  ; targets : point list }

(** The elements before an index, or the other ones. The array and the index are variables of
    a function, or a constant for the index. *)
and part = { left : bool; cut : string }

(** Something that may capture the continuation, until [stop]. *)
and event =
  { time : int
  ; path : (int * int) list
  ; stop : int ref
  ; what : [ `Save | `Call of fn list ] }

and fn =
  { params         : point list
  ; result         : point
  ; mutable events : event list
  ; mutable saves  : bool }

type construction =
  { value  : valu
  ; node   : Flow.t
  ; con    : string option (** the constructor that contains it *)
  ; block  : block
  ; fields : (int * valu) list
  ; time   : int
  ; path   : (int * int) list
  ; env    : point I.t
  ; fn     : fn
  ; dest   : point }

(** The old record, and the positions which change. *)
type reuse = { old : var; changes : int list }

type result =
  | Reuse   of reuse
  | Refused of string * why option
  | Nothing_to_reuse

let compatible p q = not (List.exists (fun (c,b) ->
  match List.assoc_opt c q with Some b' -> b <> b' | None -> false) p)

let write = "="

(** The elements of an array, which change together. The bounds do not change. *)
let elements = "#"

(** The names [elements] and [write] may be followed by a part of an array. All the names
    that contain the same cut come from the same variables: two different parts do not have
    a common element if they are used by the same call of the function. Otherwise, there is
    another name for the part that changes, because the function writes in it. *)
let is_elements l = l.[0] = '#'
let is_write l = l.[0] = '='

(** The name in the whole array for a name in this part. *)
let above part l = match part with
  | Some p when is_elements l || is_write l ->
     Printf.sprintf "%c%c%s" l.[0] (if p.left then '<' else '>') p.cut
  | _                                       -> l

(** The name in this part for a name in the whole array, if there is one. *)
let below part l = match part with
  | Some p when is_elements l || is_write l ->
     if above (Some { p with left = not p.left }) l = l then None
     else Some (String.make 1 l.[0])
  | _                                       -> Some l

(** The name without its part: a cut has no meaning in another call of the function. *)
let whole l = if is_elements l || is_write l then String.make 1 l.[0] else l

(** Two parts without a common element. What another thread does with one of them is not seen in the other one. *)
let apart p q = match (p, q) with
  | (Some p, Some q) -> p.cut = q.cut && p.left <> q.left
  | _                -> false
let array = { size = (-1, 0); index = None }

(** Instead of a field, for a value that the GC of another thread may visit. *)
let thread = "|"

(** The same for the blocks in the fields of a value. *)
let threads = "|[]"

(** The result of a lazy value, which is the same each time that we ask for it. *)
let forced = "()[]"

(** The argument of a constructor [C] has the name [C[]]. The names [C[].x] are the fields
    that are read in this argument: it is often a record in the same block. If the argument
    has another constructor [D], the fields inside have the same name [C[].D[].a field]. *)
let is_argument l = l <> forced && l <> threads && l.[String.length l - 1] = ']'
let is_inside l = String.contains l '.'
let all_fields = "a field"
let inside l s =
  let fn x = match String.index_opt x '.' with
    | None   -> l ^ "." ^ whole x
    | Some i -> l ^ "." ^ String.sub x 0 (i+1) ^ all_fields
  in
  S.map fn s

(** Instead of a field, for a use of the value that reads nothing. *)
let name = "&"

(** Is this field in the set ? *)
let mem_field l s = S.mem l s || S.mem all_fields s

(** The fields of this argument which are in a set. *)
let of_argument l s =
  let p = l ^ "." in
  let n = String.length p in
  let fn x = if String.length x > n && String.sub x 0 n = p
             then Some (String.sub x n (String.length x - n)) else None in
  let r = S.filter_map fn s in
  if S.mem all_fields s then S.add all_fields r else r

(** {5 Points and uses of a program} *)

(** Such a value is not changed in the loop, but the other threads do not see it. *)
let in_loop = "variable of a loop"

let collect : info -> calls -> (Flow.t -> (Flow.t * int * string) option -> block)
              -> point list * construction list = fun info calls block ->
  let points = ref [] in
  let constructions = ref [] in
  let clock = ref 0 in
  let tick () = incr clock; !clock in
  let point () =
    let p = { uses = []; next = []; inside = []; born = tick (); origin = None; shape = Nothing
            ; now = S.empty; later = S.empty; kept = S.empty
            ; late = M.empty; others = S.empty; name = false; shared = None; round = 0 } in
    points := p :: !points; p
  in
  let share p why =
    if p.shared = None || p.shared = Some in_loop then p.shared <- Some why in
  (* a value put in an array may also have another name: any field may be read later *)
  let keep p = p.later <- S.singleton all_fields; share p "element of an array" in
  let slots = Hashtbl.create 101 in
  let slot k i =
    try Hashtbl.find slots (k,i) with Not_found ->
      let p = point () in Hashtbl.add slots (k,i) p; p
  in
  (* the records and constructors of each projection or case analysis *)
  let sources = Hashtbl.create 101 in
  let add k = List.iter (fun u -> Hashtbl.add sources u k) (info.users k) in
  Hashtbl.iter (fun k () -> match k with
    | Flow.Rec _ | Flow.Con _ -> add k
    | _                       -> ()) info.live.nodes;
  let functions = Hashtbl.create 101 in
  let func l =
    try Hashtbl.find functions l.arg.id with Not_found ->
      let n = calls.arity l.node in
      let params = List.init n (fun _ -> point ()) in
      let f = { params; result = point (); events = []; saves = false } in
      Hashtbl.add functions l.arg.id f; f
  in
  let is_force k =
    let fs = calls.funs k in fs <> [] && List.for_all (fun (l : lam) -> l.laz <> NoLz) fs in
  (* [q] has just been read from [p] *)
  let set_origin p q =
    let read = List.hd p.uses in
    let (field, from, _) = List.find (fun (_,_,r) -> r == q) read.reads in
    q.origin <- Some { parent = p; field; read; from }
  in
  let globals = Hashtbl.create 101 in
  (* variables that are equal to a number *)
  let numbers = Hashtbl.create 101 in
  let use p u = p.uses <- u :: p.uses in
  let flow fn at branch loc =
    { fn; at; branch; loc; reads = []; writes = None; call = false; part = None; task = false
    ; targets = [] }
  in
  let conts = Hashtbl.create 101 in
  let rec glob g =
    try Hashtbl.find globals g.gname with Not_found ->
      let p = point () in
      share p "global value";
      Hashtbl.add globals g.gname p;
      let fn = { params = []; result = p; events = []; saves = false } in
      term fn I.empty [] (ref max_int) ("",0,0) p g.gterm; p

  (* [at] is the time when the value goes to [dest] *)
  and valu ?con fn env branch loc at dest v = match v with
    | (Con _ | Rec _) when value_const info v <> None -> share dest "constant value"
    | Var { const = Some (CData _); _ } -> share dest "constant value"
    | Var x           -> use (I.find x.id env) { (flow fn at branch loc) with targets = [dest] }
    | Glob { gterm = Valu (Con(_,_,None)); _ } -> dest.shape <- Other   (* there is nothing in it *)
    | Glob g          -> let p = glob g in p.next <- dest :: p.next
    | Num _
    | Unit            -> dest.shape <- Other
    | Tab(_,_,_,l)    ->
       dest.shape <- join dest.shape (Block array); List.iter (stored fn env branch loc at) l
    | Con(_,_,None)   -> dest.shape <- Other
    | Con(k,n,Some v) ->
       let c = match k with Flow.Con(_,c) -> c | _ -> assert false in
       dest.shape <- Other;
       dest.inside <- slot k 0 :: dest.inside;
       valu ~con:(k,n,c) fn env branch loc at (slot k 0) v
    | Rec(k,fields)   ->
       let loc = match k with Flow.Rec l -> l | _ -> loc in
       List.iter (fun (i,v) -> valu fn env branch loc at (slot k i) v) fields;
       let block = block k con in
       dest.shape <- join dest.shape (Block block);
       dest.inside <- List.map (fun (i,_) -> slot k i) fields @ dest.inside;
       let con = Option.map (fun (_,_,c) -> c) con in
       constructions := { value = v; node = k; con; block; fields; time = at; path = branch
                        ; env; fn; dest } :: !constructions
    | Lam l           ->
       dest.shape <- Other;
       if l.laz <> NoLz then dest.inside <- (func l).result :: dest.inside;
       body (capture fn env branch loc at l) loc l

  (* [given]: arguments of the functions that contain [l], which wait for its own ones *)
  and body ?(given=[]) env loc l =
    let f = func l in
    let rec body given env l ps = match (ps, l.body) with
      | ([p]  , t)            -> (l.arg :: given, I.add l.arg.id p env, l, t)
      | (p::ps, Valu(Lam l')) -> body (l.arg :: given) (I.add l.arg.id p env) l' ps
      | _                     -> assert false
    in
    let (given, env, last, t) = body given env l f.params in
    match t with
    (* the next arguments of this function are given before the end of the call where it is
       an argument *)
    | Valu(Lam m) when !(info.local) last && !(info.local) m -> f.result.shape <- Other;
       local ~given f env [] loc (tick ()) m
    | _                                                      -> term f env [] (ref max_int) loc f.result t

  (* This function only reads its variables during the current call. *)
  and local ?(given=[]) fn env branch loc at l =
    let call x = not (!(info.partial) l && List.memq x given) in
    body ~given (capture ~why:in_loop ~call fn env branch loc at l) loc l

  (* The variables in the body of a function, which is maybe called several times. The
     constants are free variables too. *)
  and capture ?(why="variable of a closure") ?(call=fun _ -> false) fn env branch loc at l =
    let add env' x =
      let p = I.find x.id env in
      if Hashtbl.mem conts x.id then I.add x.id p env' else
        let q = point () in
        (* the body of a lazy value is only evaluated once, but we do not know when *)
        if l.laz = NoLz then share q why;
        use p { (flow fn at branch loc) with targets = [q]; call = call x; task = l.laz = Parallel };
        I.add x.id q env'
    in
    List.fold_left add env (remove [l.arg] (fvs_term l.body []))

  (* The body of a loop is a part of the current function. *)
  and loop fn env branch stop loc l =
    let (p, res) = (point (), point ()) in
    share p "element of an array"; keep res;
    let env = I.add l.arg.id p (capture ~why:in_loop fn env branch loc (tick ()) l) in
    term fn env branch stop loc res l.body

  (* Values that are in an array are never changed. *)
  and stored fn env branch loc at v =
    let q = point () in
    keep q; valu fn env branch loc at q v

  (* [p] is only used in this function, after the evaluation of [t] *)
  and bind fn env branch stop loc p t =
    term fn env branch stop loc p t;
    p.born <- tick ();
    match t with
    | Proj(_,Var y,_)                             -> set_origin (I.find y.id env) p
    | Appl(Valu(Var y),[(k,_)]) when is_force k   -> set_origin (I.find y.id env) p
    | _                                           -> ()

  and term fn env branch stop loc dest t = match t with
    | Valu v       -> valu fn env branch loc (tick ()) dest v
    | Let(x,t,u)   ->
       (match t with Valu(Num(_,n)) -> Hashtbl.replace numbers x.id n | _ -> ());
       let p = point () in
       p.name <- true;
       (match x.const with Some (CData _) -> share p "constant value" | _ -> ());
       bind fn env branch stop loc p t;
       term fn (I.add x.id p env) branch stop loc dest u
    | Fix(x,v)     ->
       let p = point () in
       share p "recursive value";
       valu fn (I.add x.id p env) branch loc (tick ()) dest v
    | Save l       ->
       Hashtbl.add conts l.arg.id ();
       term fn (I.add l.arg.id dest env) branch stop loc dest l.body;
       (* the continuation only executes again what follows, and nothing if it only leaves [save] *)
       if not (!(info.here) l) then
         fn.events <- { time = tick (); path = branch; stop; what = `Save } :: fn.events
    | Delm l       ->
       let stop = ref max_int in
       term fn env branch stop loc dest l.body;
       stop := tick ()
    | Rest(x,t)    -> term fn env branch stop loc (I.find x.id env) t
    | Arr(_,_,o,vs,k) ->
       let loc = match Flow.source k with Flow.App(l,_) -> l | _ -> loc in
       (match o with
        | Get                     -> share dest "element of an array"
        | Min | Max | In | Meets  -> dest.shape <- Other
        | Make | Init | New | Set | Set_part | Modify | Map | Left | Right | Join | Whole ->
           dest.shape <- join dest.shape (Block array));
       let (body, vs) = match (o, vs) with
         | (Init, [a;b;Lam l]) -> (Some l, [a;b])
         | (Map , [Lam l;t])   -> (Some l, [t])
         | _                   -> (None, vs)
       in
       let (arrays, others) = match (o, vs) with
         | (Map, [f;t])       -> ([t], [f])
         | (Join, t::u::_)    -> ([t;u], [])
         | (Whole, t::_)      -> ([t], [])
         | ((Make | Init), _) -> ([], vs)
         | _                  -> ([List.hd vs], List.tl vs)
       in
       List.iter (stored fn env branch loc (tick ())) others;
       let use t = match (o, t) with
         | ((Left | Right), Var x) ->
            let cut = match List.nth vs 1 with
              | Var y when not (Hashtbl.mem numbers y.id) -> Printf.sprintf "%d:%d" x.id y.id
              | Var y    -> Printf.sprintf "%d:=%Ld" x.id (Hashtbl.find numbers y.id)
              | Num(_,n) -> Printf.sprintf "%d:=%Ld" x.id n
              | _        -> Printf.sprintf "%d?%d" x.id (tick ())
            in
            use (I.find x.id env) { (flow fn (tick ()) branch loc) with
                                    targets = [dest]; part = Some { left = o = Left; cut } }
         (* the result may be in the same block *)
         | ((Join | Whole), Var x) ->
            use (I.find x.id env) { (flow fn (tick ()) branch loc) with
                                    reads = [(elements, [], point ())]; targets = [dest] }
         | ((Left | Right | Join | Whole), _) -> valu fn env branch loc (tick ()) dest t
         | ((Set | Set_part | Modify), Var _) when List.mem_assq t !(info.updates) ->
            constructions := { value = t; node = k; con = None; block = array; fields = []
                             ; time = tick (); path = branch; env; fn; dest } :: !constructions
         | ((Min | Max | In | New), Var _)                   -> ()
         | _                                                 ->
            read fn env branch loc t [(elements, [], point ())]
       in
       List.iter use arrays;
       let give f =
         List.iter (fun p -> share p "element of an array") f.params; keep f.result;
         f
       in
       Option.iter (loop fn env branch stop loc) body;
       let fs = if body <> None then [] else List.map (fun l -> give (func l)) (calls.funs k) in
       if fs <> [] then
         fn.events <- { time = tick (); path = branch; stop; what = `Call fs } :: fn.events
    | Ext(e,vs)    ->
       (* C reads the elements, or changes them after [Modify], which is an update *)
       let arg (a : Prim.argument) (_,v) = match (a, v) with
         | (Table _, Var _) -> read fn env branch loc v [(elements, [], point ())]
         | _                -> ()
       in
       List.iter2 arg e.args vs; dest.shape <- Other
    | Prnt _
    | Clock _
    | Oper _
    | Nat _
    | Fail _       -> dest.shape <- Other
    | Proj(k,v,l)  ->
       let loc = match k with Flow.Prj(l,_) -> l | _ -> loc in
       let from = List.map (fun r -> slot r (Layout.field info.layout r l))
                    (Hashtbl.find_all sources k) in
       read fn env branch loc v [(l, from, dest)]
    | Case(k,v,bs) ->
       let loc = match k with Flow.Cas l -> l | _ -> loc in
       let cs = Hashtbl.find_all sources k in
       let id = tick () in
       let bs = List.mapi (fun i (c,x,t) -> (i, c, x, t, point ())) bs in
       let fields (_,c,_,_,p) =
         let named = function Flow.Con(_,c') -> c = c' | _ -> false in
         (c ^ "[]", List.map (fun k -> slot k 0) (List.filter named cs), p)
       in
       read fn env branch loc v (List.map fields bs);
       (match v with
        | Var y -> List.iter (fun (_,_,_,_,p) -> set_origin (I.find y.id env) p) bs
        | _     -> ());
       (* [v] is not a block in the branch of a constructor without argument *)
       let is_atom c =
         let args k = match k with
           | Flow.Con(_,c') when c = c' -> Hashtbl.find_all info.cons k
           | _                          -> []
         in
         List.for_all ((=) None) (List.concat_map args cs) in
       let one (i,c,x,t,p) =
         let env = match v with
           | Var y when is_atom c -> let q = point () in q.shape <- Other; I.add y.id q env
           | _                    -> env
         in
         term fn (I.add x.id p env) ((id,i)::branch) stop loc dest t
       in
       List.iter one bs
    | Appl(Valu v,[(k,_)]) when is_force k ->
       let loc = match Flow.source k with Flow.App(l,_) -> l | _ -> loc in
       let fs = List.map func (calls.funs k) in
       fn.events <- { time = tick (); path = branch; stop; what = `Call fs } :: fn.events;
       read fn env branch loc v [(forced, List.map (fun f -> f.result) fs, dest)]
    | Appl(t,args) ->
       (* the arguments are evaluated from right to left, then the function *)
       let locals = ref [] in
       let arg (k,u) acc = match u with
         | Valu(Var x) -> (k, I.find x.id env) :: acc
         | Valu(Lam l) when !(info.local) l && calls.arity (fst (List.hd args)) >= List.length args ->
            locals := l :: !locals;
            let p = point () in p.shape <- Other; (k,p) :: acc
         | _           ->
            let p = point () in
            bind fn env branch stop loc p u; (k,p) :: acc
       in
       let args = List.fold_right arg args [] in
       (match t with
        | Valu(Var _) -> ()
        | _           -> term fn env branch stop loc (point ()) t);
       let closures at = List.iter (local fn env branch loc at) !locals in
       apply ~closures fn branch stop loc dest args

  and read fn env branch loc v reads =
    let p = match v with
      | Var x -> I.find x.id env
      | _     -> let p = point () in valu fn env branch loc (tick ()) p v; p
    in
    List.iter (fun (_,from,q) -> List.iter (fun r -> r.next <- q :: r.next) from) reads;
    use p { (flow fn (tick ()) branch loc) with reads }

  and apply ?(closures=ignore) fn branch stop loc dest args =
    let k = fst (List.hd args) in
    let loc = match Flow.source k with Flow.App(l,_) -> l | _ -> loc in
    match calls.arity k with
    | exception Not_found -> ()
    | n                   ->
       let now = List.filteri (fun i _ -> i < n) args in
       let later = List.filteri (fun i _ -> i >= n) args in
       let fs = List.map func (calls.funs k) in
       let at = tick () in
       let give i (_,p) =
         let targets = List.map (fun f -> List.nth f.params i) fs in
         use p { (flow fn at branch loc) with call = true; targets }
       in
       List.iteri give now; closures at;
       fn.events <- { time = at; path = branch; stop; what = `Call fs } :: fn.events;
       let res = if later = [] then dest else point () in
       List.iter (fun f -> f.result.next <- res :: f.result.next) fs;
       if later <> [] then apply fn branch stop loc dest later
  in
  List.iter (fun g -> ignore (glob g)) !(info.defs);
  (* functions that may capture the continuation of their caller *)
  let changed = ref true in
  let saves e = !(e.stop) = max_int && match e.what with
    | `Save    -> true
    | `Call fs -> List.exists (fun f -> f.saves) fs
  in
  let fn _ f =
    if not f.saves && List.exists saves f.events then (f.saves <- true; changed := true)
  in
  while !changed do changed := false; Hashtbl.iter fn functions done;
  (* what several threads can reach *)
  if Hashtbl.fold (fun _ l b -> b || l.laz = Parallel) info.lams false then
    List.iter (fun p -> if p.shared <> None && p.shared <> Some in_loop then p.later <- S.add thread p.later) !points;
  (!points, !constructions)

(** {5 Propagation} *)

(** Fields read by a use, before its end and after. *)
let read_now u =
  let add s (l,_,q) = S.add l (if is_argument l then S.union (inside l q.now) s else s) in
  let now = List.fold_left add S.empty u.reads in
  let now = if u.writes = None then now else S.add write now in
  let fn s p = if u.call || p.name then S.union (S.map (above u.part) p.now) s else s in
  List.fold_left fn now u.targets

let read_later u =
  let fn s p = S.union p.later (if u.call || p.name then s else S.union p.now s) in
  let s = S.map (above u.part) (List.fold_left fn S.empty u.targets) in
  let add s (l,_,q) = if is_argument l then S.union (inside l q.later) s else s in
  let s = List.fold_left add s u.reads in
  if u.task then S.add threads s else s

let any p = S.union p.now p.later

(** Only the variables of a function keep the parts of the names: the other points are also used by other calls. *)
let keep_parts p s = if p.name then s else S.map whole s

(** Fields read by [v] after the use [u] of the same function. If [v] is before [u] and
    gives another name to the value, we look at the uses of this name. *)
let rec read_after (u : use) (v : use) =
  let s = read_after_all u v in
  if apart u.part v.part then S.diff s (S.of_list [thread; threads]) else s

and read_after_all u v =
  let all = S.union (read_now v) (read_later v) in
  if v.at >= u.at then all else if v.call then read_later v else
    let point s p =
      let use s (w : use) =
        if w.fn != u.fn then S.union (any p) s
        else if compatible u.branch w.branch then S.union (read_after u w) s else s
      in
      let s = List.fold_left (fun s q -> S.union (any q) s) s p.next in
      List.fold_left use (S.union (S.inter p.later (S.of_list [thread; threads; all_fields])) s) p.uses
    in
    let s = S.map (above v.part) (List.fold_left point S.empty v.targets) in
    let argument s (l,_,q) = if is_argument l then S.union (inside l (point S.empty q)) s else s in
    let s = List.fold_left argument s v.reads in
    (* a task may be copying the block *)
    if v.task then S.add thread (S.add threads s) else s

(** Fields read by [v] and whose value may still be examined at the time of [u], or after
    the end of the function without [u]. *)
let rec read_kept ?u v =
  let fn s (l,_,q) =
    let alive s w =
      let (possible, after) = match u with
        | None   -> (true, false)
        | Some u -> (compatible u.branch w.branch, w.at >= u.at)
      in
      if not possible then s else
        let s = S.union (read_later w) (S.union (read_kept ?u w) s) in
        if after then S.add name (S.union (read_now w) s) else s
    in
    let read = List.fold_left alive S.empty q.uses in
    let read = if q.origin = None then S.union (any q) read else read in
    if S.is_empty read then s else
      S.add l (if is_argument l then S.union (inside l (S.remove name read)) s else s)
  in
  let s = List.fold_left fn S.empty v.reads in
  if v.call then List.fold_left (fun s p -> S.union p.kept s) s v.targets else s

let names late = S.of_seq (Seq.map fst (M.to_seq late))
let union_why = M.union (fun _ w _ -> Some w)

(** Fields of a value of [p] read elsewhere after its use [u], and those with a value that
    may still be examined after [u]. For a field of another variable, we also look at the
    uses of this variable. *)
let elsewhere : point -> use -> why M.t * S.t = fun p u ->
  let add v l late = if M.mem l late then late else M.add l (u.loc, v.loc) late in
  let rec view p skip =
    let fn (late, others) v =
      if v == skip || not (compatible u.branch v.branch) then (late, others) else
        let after = read_after u v in
        if v.at < u.at then
          (S.fold (add v) after late,
           S.union others (S.union after (read_kept ~u v)))
        else
          (S.fold (add v) after late, S.union after others)
    in
    let (late, others) = List.fold_left fn (p.late, p.others) p.uses in
    match p.origin with
    | None   -> (late, others)
    | Some o ->
       let (after, fs) = view o.parent o.read in
       let visited = S.mem thread fs || S.mem threads fs in
       if not (mem_field o.field fs || visited) then (late, others) else
         let (s, kept) =
           if is_argument o.field then (of_argument o.field (names after), of_argument o.field fs)
           else let s = List.fold_left (fun s r -> S.union s (any r)) S.empty o.from in (s, s) in
         let s = if visited then S.add thread (S.add threads s) else s in
         (S.fold (add o.read) s late, S.union s (S.union kept others))
  in
  view p u

(** Can the instructions before [u] be executed again after it, with the same value ? *)
let replayed : point -> fn -> int -> (int * int) list -> bool =
  fun p fn at branch ->
  let test (e : event) =
    p.born < e.time && e.time < at && at <= !(e.stop) && compatible e.path branch
    && match e.what with `Save -> true | `Call fs -> List.exists (fun f -> f.saves) fs
  in
  List.exists test fn.events

(** The sets only grow, so the number of steps is at most the number of fields for each
    point. [read] is what [points] need about the uses. *)
let propagate : point list * point list -> unit = fun (points, read) ->
  (* what is examined again when a point changes: a use of another point, or where its value goes *)
  let users = Hashtbl.create 1001 and results = Hashtbl.create 1001 and todo = Queue.create () in
  let wait ((waiting, _) as e) = if not !waiting then (waiting := true; Queue.add e todo) in
  let rec grow p (now, later, kept) =
    let fresh s t = S.diff (keep_parts p t) s in
    let (now, later, kept) = (fresh p.now now, fresh p.later later, fresh p.kept kept) in
    if not (S.is_empty now && S.is_empty later && S.is_empty kept) then
      begin
        p.now <- S.union p.now now; p.later <- S.union p.later later; p.kept <- S.union p.kept kept;
        List.iter wait (Hashtbl.find_all users p.born);
        List.iter (fun (news, e) -> news := S.union now (S.union later !news); wait e) (Hashtbl.find_all results p.born);
        in_thread p
      end
  and in_thread p =
    if S.mem thread (any p) || S.mem threads (any p) then
      List.iter (fun q -> if not (S.mem thread q.later) then grow q (S.empty, S.singleton thread, S.empty)) p.inside
  in
  let start p =
    let add_user e q = Hashtbl.add users q.born e in
    let next q =
      let news = ref (any q) in
      let e = (ref false, fun () -> let l = !news in news := S.empty; grow p (S.empty, l, S.empty)) in
      Hashtbl.add results q.born (news, e); wait e
    in
    let use u =
      let e = (ref false, fun () -> grow p (read_now u, read_later u, read_kept u)) in
      let seen = Hashtbl.create 11 in
      (* [read_kept] also examines the uses of a field *)
      let rec all u = List.iter (add_user e) u.targets; List.iter (fun (_,_,q) -> field q) u.reads
      and field q = if not (Hashtbl.mem seen q.born) then (Hashtbl.add seen q.born (); add_user e q; List.iter all q.uses) in
      all u; wait e
    in
    List.iter next p.next; List.iter use p.uses; in_thread p
  in
  List.iter start read;
  while not (Queue.is_empty todo) do
    let (waiting, f) = Queue.take todo in waiting := false; f ()
  done;
  let changed = ref true in
  let round = ref 0 in
  let give q late others shared shape =
    let others = keep_parts q others and shape = join q.shape shape in
    let known l _ = M.mem (if q.name then l else whole l) q.late in
    if not (M.for_all known late && S.subset others q.others) || shape <> q.shape || (q.shared = None && shared <> None) then
      begin
        let late = if q.name then late else M.fold (fun l -> M.add (whole l)) late M.empty in
        q.late <- union_why q.late late; q.others <- S.union q.others others; q.shape <- shape;
        if q.shared = None then q.shared <- shared;
        q.round <- !round; changed := true
      end
  in
  let forward p =
    List.iter (fun q -> give q p.late p.others p.shared p.shape) p.next;
    let fn u =
      let (late, others) = elsewhere p u in
      let shared = match p.shared with
        | None when replayed p u.fn u.at u.branch -> Some "a continuation is saved before"
        | s                      -> s
      in
      let into l why late = match below u.part l with
        | Some l -> M.add l why late
        | None   -> late
      in
      let late_in = M.fold into late M.empty
      and others_in = S.filter_map (below u.part) others in
      List.iter (fun q -> give q late_in others_in shared p.shape) u.targets;
      let keep (q, same) =
        give q (M.filter (fun l _ -> same l) late) S.empty shared Nothing
      in
      Option.iter keep u.writes;
      let field (l,from,q) =
        (* the same field may be read elsewhere: the other uses of [p] are examined
           later if [q] has an origin *)
        let (late, others) = if q.origin = None then (late, others) else (p.late, p.others) in
        let (s, kept) =
          if is_argument l then (of_argument l (names late), of_argument l others)
          else if not (mem_field l others) then (S.empty, S.empty)
          else let s = List.fold_left (fun s r -> S.union s (any r)) S.empty from in (s, s)
        in
        give q (M.of_seq (Seq.map (fun l -> (l, (u.loc, u.loc))) (S.to_seq s))) kept shared
          Nothing
      in
      List.iter field u.reads
    in
    List.iter fn p.uses
  in
  (* what [forward] gives only depends on the point, and on the variable that has it as a field *)
  let rec recent p = p.round >= !round - 1 || (match p.origin with None -> false | Some o -> recent o.parent) in
  List.iter (fun p -> p.round <- 0) points;
  changed := true;
  while !changed do incr round; changed := false; List.iter (fun p -> if recent p then forward p) points done

(** {5 Points that matter} *)

(** The variables that may be the old value of [c]: [x], or the argument of its constructor in
    a branch of a case analysis. *)
let may_be_old c x =
  match I.find_opt x.id c.env with
  | None   -> []
  | Some q ->
     let fn _ p l = match p.origin with
       | _ when p == q                  -> p :: l
       | Some o when o.parent == q      -> p :: l
       | _                              -> l
     in
     I.fold fn c.env []

(** Most of the points of a program cannot give their value to these [olds]. The first list is
    the ones that can, and the second one is what is read from them. *)
let useful : point list -> (construction * point list) list -> point list * point list = fun points olds ->
  (* [born] is different for each point *)
  let closure next starts =
    let seen = Hashtbl.create 1001 in
    let rec fn = function
      | []     -> ()
      | p :: l -> if Hashtbl.mem seen p.born then fn l else
                    (Hashtbl.add seen p.born (); fn (List.rev_append (next p) l))
    in
    fn starts; List.filter (fun p -> Hashtbl.mem seen p.born) points
  in
  let givers = Hashtbl.create 1001 and owners = Hashtbl.create 1001 in
  let edge p q = Hashtbl.add givers q.born p in
  let read_by u = List.map (fun (_,_,q) -> q) u.reads in
  let fn p =
    List.iter (edge p) p.next;
    List.iter (fun u -> List.iter (edge p) u.targets; Option.iter (fun (q,_) -> edge p q) u.writes; List.iter (edge p) (read_by u)) p.uses;
    Option.iter (fun o -> edge o.parent p) p.origin;
    List.iter (fun q -> Hashtbl.add owners q.born p) p.inside
  in
  List.iter fn points;
  (* the new value will be in the old block *)
  List.iter (fun (c, l) -> List.iter (fun p -> edge p c.dest) l) olds;
  let above = closure (fun p -> Hashtbl.find_all givers p.born) (List.concat_map snd olds) in
  let sources p =
    let l = List.concat_map (fun u -> List.concat_map (fun (_,from,_) -> from) u.reads) p.uses in
    p :: (match p.origin with None -> l | Some o -> o.from @ l)
  in
  let next p = Hashtbl.find_all owners p.born @ p.next @ List.concat_map (fun u -> u.targets @ read_by u) p.uses in
  (above, closure next (List.concat_map sources above))

(** {5 Choice of the old records} *)

(** Without [all], only for the records with an old one given by the user. *)
let analyse : all:bool -> info -> calls
              -> (Flow.t -> (Flow.t * int * string) option -> block)
              -> (construction * result) list = fun ~all info calls block ->
  let (points, constructions) = collect info calls block in
  let find c = List.assq_opt c.value !(info.updates) in
  let points =
    let old c = Option.map (fun x -> (c, may_be_old c x)) (find c) in
    if all then (points, points) else useful points (List.filter_map old constructions)
  in
  propagate points;
  (* a use of [p] to write the record in its block *)
  let changed c changes l =
    is_elements l || is_inside l || l = all_fields
    (* an array has no field: it is another value of the same variable *)
    || c.block <> array && not (is_write l) && l <> thread && l.[String.length l - 1] <> ']'
    && List.mem (Layout.field info.layout c.node l) changes
  in
  let use c p changes =
    let same l = not (is_write l) && not (changed c changes l) in
    let loc = match Flow.source c.node with Flow.Rec l | Flow.App(l,_) -> l | _ -> ("",0,0) in
    { fn = c.fn; at = c.time; branch = c.path; loc; reads = []; writes = Some (c.dest, same)
    ; call = false; part = None; task = false; targets = [] }
  in
  let changes c p =
    let same (i,v) = match v with
      | Var x ->
         (match (try (I.find x.id c.env).origin with Not_found -> None) with
          | Some o     -> o.parent == p && Layout.field info.layout c.node o.field = i
          | None       -> false)
      | _     -> false
    in
    List.map fst (List.filter (fun f -> not (same f)) c.fields)
  in
  let test c p u changes =
    match p.shared with
    | Some s                                -> Refused(s, None)
    | None when replayed p c.fn c.time c.path ->
       Refused("a continuation is saved before", None)
    | None                                  ->
       let late = fst (elsewhere p u) in
       let bad l _ = is_write l || l = thread || changed c changes l in
       match M.choose_opt (M.filter bad late) with
       | Some (l,w) -> Refused(l, Some w)
       | None       -> Nothing_to_reuse
  in
  let names = Hashtbl.create 101 in
  let rec valu v = match v with
    | Lam l           -> Hashtbl.replace names l.arg.id l.arg; term l.body
    | Con(_,_,Some v) -> valu v
    | Rec(_,fs)       -> List.iter (fun (_,v) -> valu v) fs
    | Tab(_,_,_,l)    -> List.iter valu l
    | _               -> ()
  and term t = match t with
    | Valu v | Proj(_,v,_)  -> valu v
    | Fix(_,v)              -> valu v
    | Appl(t,l)             -> term t; List.iter (fun (_,u) -> term u) l
    | Let(x,t,u)            -> Hashtbl.replace names x.id x; term t; term u
    | Save l | Delm l       -> term l.body
    | Rest(_,t)             -> term t
    | Case(_,v,l)           ->
       valu v; List.iter (fun (_,x,t) -> Hashtbl.replace names x.id x; term t) l
    | Arr(_,_,_,vs,_)       -> List.iter valu vs
    | Ext(_,vs)             -> List.iter (fun (_,v) -> valu v) vs
    | Prnt _ | Clock _ | Oper _ | Nat _ | Fail _ -> ()
  in
  List.iter (fun g -> term g.gterm) !(info.defs);
  (* first choose the old record with the smallest number of changes, then test it with
     the other constructions that write in a block *)
  let accept c id p changes =
    let u = use c p changes in
    p.uses <- u :: p.uses;
    (c, Reuse { old = Hashtbl.find names id; changes }, Some (p,u))
  in
  let given c x =
    let is_old id p = match (I.find_opt x.id c.env, p.origin, c.con) with
      (* an array may have been in the same variable as other values: its type is enough *)
      | (Some q, _     , _     ) when p == q -> id = x.id && (c.block = array || q.shape <> Other)
      (* argument of the constructor in a branch of a case analysis of [x] *)
      | (Some q, Some o, Some s)             -> o.parent == q && o.field = s ^ "[]"
      | _                                    -> false
    in
    (* the record with the smallest number of changes *)
    let order (_,p) (_,q) = compare (List.length (changes c p)) (List.length (changes c q)) in
    match List.stable_sort order (I.bindings (I.filter is_old c.env)) with
    | []                                   -> (c, Refused("no old record", None), None)
    | (_,p)::_ when c.block <> array && p.shape <> Block c.block && p.shared = None ->
       (c, Refused("the old record has another shape", None), None)
    | (id,p)::_                            ->
       let changes = changes c p in
       match test c p (use c p changes) changes with
       | Nothing_to_reuse -> accept c id p changes
       | r                -> (c, r, None)
  in
  let choose c =
    let fn id p acc =
      let read = List.exists (fun u -> u.reads <> [] && u.at < c.time) p.uses in
      if p.shape <> Block c.block || not read then acc else
        let changes = changes c p in
        (id, p, changes, test c p (use c p changes) changes) :: acc
    in
    let all = I.fold fn c.env [] in
    let order (_,_,c1,r1) (_,_,c2,r2) =
      compare (r1 <> Nothing_to_reuse, List.length c1)
        (r2 <> Nothing_to_reuse, List.length c2)
    in
    match List.sort order all with
    | []                -> (c, Nothing_to_reuse, None)
    | (id,p,l,Nothing_to_reuse)::_ -> accept c id p l
    | (_,_,_,r)::_      -> (c, r, None)
  in
  let (updates, others) = List.partition (fun c -> find c <> None) constructions in
  let chosen = List.map (fun c -> given c (Option.get (find c))) updates in
  let others = List.filter (fun c -> c.block <> array) others in
  let chosen = chosen @ if all then List.map choose others else [] in
  propagate points;
  let check (c, r, u) = match (r, u) with
    | (Reuse { changes; _ }, Some (p,u)) ->
       (match test c p u changes with Nothing_to_reuse -> (c, r) | r -> (c, r))
    | _                                  -> (c, r)
  in
  List.map check chosen

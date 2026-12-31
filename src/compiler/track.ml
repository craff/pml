(** Functions that may arrive at each application, following the variables, the arguments and
    the results of the functions of the program. The flow graph given by typing is about the
    source: it does not separate the copies of a function, nor its different uses.

    A function escapes when it is stored in a block or in an array, given to an unknown
    function or captured by a continuation: we only use the flow graph for these ones. *)

open Ir

type set = All | Set of lam list

(** Where a value goes. *)
type dest = Escape | Cell of set ref

type t =
  { uses  : (Flow.t, Flow.t list) Hashtbl.t (** all the applications of a function *)
  ; funs  : (Flow.t, Flow.t list) Hashtbl.t (** all the functions of an application *)
  ; here : lam -> bool
  (** The continuation given to this function by [save] is not used after the end of [save]. *)
  ; local : lam -> bool
  (** Given as an argument, this function is not used after the end of the call. *)
  ; partial : lam -> bool
  (** Is it the result of an application? It is then used after the end of this one. *) }

(** The direct parts of a term, and the values in it. *)
let parts : term -> term list * valu list = fun t -> match t with
  | Valu v | Fix(_,v) | Proj(_,v,_)
  | Nat(v,_,_)            -> ([], [v])
  | Let(_,t,u)            -> ([t;u], [])
  | Appl(t,l)             -> (t :: List.map snd l, [])
  | Case(_,v,bs)          -> (List.map (fun (_,_,t) -> t) bs, [v])
  | Save l | Delm l       -> ([l.body], [])
  | Rest(x,t)             -> ([t], [Var x])
  | Oper(_,_,vs,_)
  | Arr(_,_,_,vs,_)       -> ([], vs)
  | Ext(_,vs)             -> ([], List.map snd vs)
  | Prnt _ | Clock _
  | Fail _                -> ([], [])

let rec iter fn t =
  fn t;
  let rec valu v = match v with
    | Lam l           -> iter fn l.body
    | Con(_,_,Some v) -> valu v
    | Rec(_,fs)       -> List.iter (fun (_,v) -> valu v) fs
    | Tab(_,_,_,l)    -> List.iter valu l
    | Con _ | Var _ | Glob _ | Num _ | Unit -> ()
  in
  let (ts, vs) = parts t in
  List.iter (iter fn) ts; List.iter valu vs

(** Is the lazy value [x] always forced by [t], without any other use ? *)
let is_forced x t =
  let force t = match t with
    | Appl(Valu(Var y),[(_,Valu Unit)]) -> x == y
    | _                                 -> false
  in
  let rec always t = force t || match t with
    | Case(_,_,bs)      -> bs <> [] && List.for_all (fun (_,_,t) -> always t) bs
    | Let _ | Appl _    -> List.exists always (fst (parts t))
    | _                 -> false
  in
  let rec only t = force t || match t with
    | Valu(Var y) -> x != y
    | _           ->
       let (ts, vs) = parts t in
       List.for_all only ts && not (List.memq x (List.fold_right fvs_valu vs []))
  in
  always t && only t

(** Is the continuation [k] only used by the evaluation of [t], if [dies] gives the functions which
    are not used later ? If another continuation starts it again, the stack is also the same. *)
let rec only_here dies k t =
  let rec valu v = match v with
    | Lam l           -> not (List.memq k (fvs_term l.body [])) || dies l && only_here dies k l.body
    | Con(_,_,Some v) -> valu v
    | Rec(_,fs)       -> List.for_all (fun (_,v) -> valu v) fs
    | Tab(_,_,_,l)    -> List.for_all valu l
    | Con _ | Var _ | Glob _ | Num _ | Unit -> true
  in
  let (ts, vs) = parts t in
  List.for_all (only_here dies k) ts && List.for_all valu vs

(** A function is not local if it escapes, if another one returns it, or if it is captured by
    a function which is not local or by a lazy value which is maybe computed later. With
    continuations, a function may leave before the end: then we know nothing. *)
let find_local info escaped seen vars results =
  let bad = Hashtbl.copy escaped in
  let continuations = ref false in
  let forced = Hashtbl.create 101 and lams = ref [] in
  let content c = match !c with All -> [] | Set s -> s in
  let term t = match t with
    | Save _ | Delm _ | Rest _                      -> continuations := true
    | Let(x,Valu(Lam l),u) when l.laz <> NoLz && is_forced x u -> Hashtbl.replace forced l.arg.id ()
    | _                                             -> ()
  in
  List.iter (fun g -> iter term g.gterm) !(info.defs);
  Hashtbl.iter (fun _ l -> lams := l :: !lams) info.lams;
  let is_child (l : lam) id = match l.body with Valu(Lam m) -> m.arg.id = id | _ -> false in
  let returned (l : lam) =
    match Hashtbl.find_opt results l.arg.id with
    | None   -> ()
    | Some c ->
       List.iter (fun (m : lam) ->
         if not (is_child l m.arg.id) then Hashtbl.replace bad m.arg.id ()) (content c)
  in
  List.iter returned !lams;
  let captured (l : lam) =
    let xs = remove [l.arg] (fvs_term l.body []) in
    List.concat_map (fun (x : var) ->
      match Hashtbl.find_opt vars x.id with Some c -> content c | None -> []) xs in
  let all = List.map (fun l -> (l, captured l)) !lams in
  let is_bad (l : lam) = Hashtbl.mem bad l.arg.id || not (Hashtbl.mem seen l.arg.id) in
  let changed = ref true in
  let set (l : lam) =
    if not (Hashtbl.mem bad l.arg.id) then (Hashtbl.add bad l.arg.id (); changed := true) in
  let fn (l, ms) =
    let dies = if l.laz = NoLz then not (is_bad l) else Hashtbl.mem forced l.arg.id in
    if not dies then List.iter set ms;
    (* the next arguments of the same function *)
    match l.body with Valu(Lam m) when is_bad m -> set l | _ -> ()
  in
  while !changed do changed := false; List.iter fn all done;
  let dies l = l.laz = NoLz && not (is_bad l) in
  (dies, fun l -> not !continuations && dies l)

let run : info -> t = fun info ->
  let changed = ref true in
  let table () = Hashtbl.create 1001 in
  let find tbl k =
    try Hashtbl.find tbl k with Not_found -> let c = ref (Set []) in Hashtbl.add tbl k c; c in
  let (vars, globs, params, results, args) = (table (), table (), table (), table (), table ()) in
  let (escaped, calls, unknown, seen, given) = (table (), table (), table (), table (), table ()) in
  let mem l = List.exists (fun (m : lam) -> m.arg.id = l.arg.id) in
  let var (x : var) = find vars x.id in
  let result (l : lam) = find results l.arg.id in
  (* a function in a cell with unknown values escapes *)
  let rec add c l = match !c with
    | All   -> escape l
    | Set s -> if not (mem l s) then (c := Set (l::s); changed := true)
  and all c = match !c with
    | All   -> ()
    | Set s -> c := All; changed := true; List.iter escape s
  and flow s dest = match (s, dest) with
    | (Set s, Cell c) -> List.iter (add c) s
    | (All  , Cell c) -> all c
    | (Set s, Escape) -> List.iter escape s
    | (All  , Escape) -> ()
  and escape l =
    if not (Hashtbl.mem escaped l.arg.id) then
      begin
        Hashtbl.add escaped l.arg.id (); changed := true;
        all (var l.arg); flow !(result l) Escape
      end
  in
  let rec valu dest v = match v with
    | Var x           -> flow !(var x) dest
    | Glob g          -> flow !(find globs g.gname) dest
    | Lam l           ->
       Hashtbl.replace seen l.arg.id ();
       term (Cell (result l)) l.body;
       if Hashtbl.mem escaped l.arg.id then flow !(result l) Escape;
       flow (Set [l]) dest
    | Unit            -> ()
    | Con(_,_,Some v) -> valu Escape v; flow All dest
    | Rec(_,fs)       -> List.iter (fun (_,v) -> valu Escape v) fs; flow All dest
    | Tab(_,_,_,l)    -> List.iter (valu Escape) l; flow All dest
    | Con(_,_,None)
    | Num _           -> flow All dest
  (* the functions [fs] are applied to the value in the cell [arg] *)
  and apply k fs arg =
    let calls = find calls k in
    match fs with
    | All    ->
       if not (Hashtbl.mem unknown k) then (Hashtbl.add unknown k (); changed := true);
       flow !arg Escape; All
    | Set fs ->
       let call res l =
         add calls l; flow !arg (Cell (var l.arg));
         match (res, !(result l)) with
         | (Set r, Set s) -> Set (List.filter (fun l -> not (mem l r)) s @ r)
         | _              -> All
       in
       List.fold_left call (Set []) fs
  and term dest t = match t with
    | Valu v           -> valu dest v
    | Let(x,t,u)       -> term (Cell (var x)) t; term dest u
    | Fix(x,v)         -> valu (Cell (var x)) v; flow !(var x) dest
    | Appl(t,l)        ->
       let head = find params (fst (List.hd l)) in
       term (Cell head) t;
       let arg fs (k,u) = let c = find args k in term (Cell c) u; apply k fs c in
       let res = List.fold_left arg !head l in
       (match res with
        | All   -> ()
        | Set s -> List.iter (fun (l : lam) -> Hashtbl.replace given l.arg.id ()) s);
       flow res dest
    | Case(_,v,bs)     ->
       valu Escape v; List.iter (fun (_,x,t) -> all (var x); term dest t) bs
    | Save l | Delm l  -> all (var l.arg); term Escape l.body; flow All dest
    | Rest(_,t)        -> term Escape t; flow All dest
    | Arr(_,_,o,vs,k)  ->
       let (f, vs) = match (o, vs) with
         | (Prim.Init, [a;b;f]) -> (Some f, [a;b])
         | (Prim.Map , [f;t])   -> (Some f, [t])
         | _                    -> (None, vs)
       in
       List.iter (valu Escape) vs;
       let fn f =
         let head = find params k in
         valu (Cell head) f; flow (apply k !head (ref All)) Escape in
       Option.iter fn f; flow All dest
    | Proj(_,v,_)      -> valu Escape v; flow All dest
    | Oper(_,_,vs,_)   -> List.iter (valu Escape) vs; flow All dest
    | Ext(_,vs)        -> List.iter (fun (_,v) -> valu Escape v) vs; flow All dest
    | Nat(v,_,_)       -> valu Escape v; flow All dest
    | Prnt _ | Clock _
    | Fail _           -> flow All dest
  in
  while !changed do
    changed := false;
    List.iter (fun g -> term (Cell (find globs g.gname)) g.gterm) !(info.defs)
  done;
  let (dies, local) = find_local info escaped seen vars results in
  let here l = only_here dies l.arg l.body in
  let res = { uses = table (); funs = table (); here; local; partial = fun l -> Hashtbl.mem given l.arg.id } in
  let node (l : lam) = l.node in
  let nodes c = match !c with
    | All   -> assert false
    | Set s -> List.sort_uniq compare (List.map node s)
  in
  let call k c = if not (Hashtbl.mem unknown k) then Hashtbl.replace res.funs k (nodes c) in
  Hashtbl.iter call calls;
  let tracked l = Hashtbl.mem seen l.arg.id && not (Hashtbl.mem escaped l.arg.id) in
  let lam k _ =
    if List.for_all tracked (Hashtbl.find_all info.lams k) then Hashtbl.replace res.uses k [] in
  Hashtbl.iter lam info.lams;
  let use k c =
    let fn f = match Hashtbl.find_opt res.uses f with
      | Some l -> Hashtbl.replace res.uses f (k::l)
      | None   -> ()
    in
    List.iter fn (nodes c)
  in
  Hashtbl.iter use calls; res

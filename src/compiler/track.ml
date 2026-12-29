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
  ; funs  : (Flow.t, Flow.t list) Hashtbl.t (** all the functions of an application *) }

let run : info -> t = fun info ->
  let changed = ref true in
  let table () = Hashtbl.create 1001 in
  let find tbl k =
    try Hashtbl.find tbl k with Not_found -> let c = ref (Set []) in Hashtbl.add tbl k c; c in
  let (vars, globs, params, results, args) = (table (), table (), table (), table (), table ()) in
  let (escaped, calls, unknown, seen) = (table (), table (), table (), table ()) in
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
       flow (List.fold_left arg !head l) dest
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
    | Nat(v,_,_)       -> valu Escape v; flow All dest
    | Prnt _ | Clock _
    | Fail _           -> flow All dest
  in
  while !changed do
    changed := false;
    List.iter (fun g -> term (Cell (find globs g.gname)) g.gterm) !(info.defs)
  done;
  let res = { uses = table (); funs = table () } in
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

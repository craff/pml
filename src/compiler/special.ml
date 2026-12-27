(** Copies of the functions for the arguments that are known: functions, and constructors
    without argument that the function tests. A recursive function calls its copy when
    the argument does not change. *)

open Ir

(** Greatest size of the functions which are copied, and size of all the copies. *)
let max_size = ref 400
let max_total = ref 20_000

(** Definition of a function: its name if it is recursive, its arguments, its body. *)
type def = { self : var option; chain : lam list; body : term }

let definition : glob -> def option = fun g ->
  let rec chain (l : lam) = match l.body with
    | Valu(Lam l') when l'.laz = NoLz -> let (ls, t) = chain l' in (l::ls, t)
    | t                               -> ([l], t)
  in
  let make self (l : lam) =
    let free = List.filter (fun x -> Some x.id <> Option.map (fun y -> y.id) self)
                 (fvs_lam l []) in
    if l.laz <> NoLz || free <> [] then None else
      let (chain, body) = chain l in Some { self; chain; body }
  in
  match g.gterm with
  | Valu(Lam l)  -> make None l
  | Fix(x,Lam l) -> make (Some x) l
  | _            -> None

(** Apply a function to all the subterms and values. *)
let iter ~term ~valu t = match t with
  | Valu v | Fix(_,v) | Proj(_,v,_) -> valu v
  | Appl(t,l)      -> term t; List.iter (fun (_,u) -> term u) l
  | Let(_,t,u)     -> term t; term u
  | Save l | Delm l -> term l.body
  | Rest(_,t)      -> term t
  | Case(_,v,bs)   -> valu v; List.iter (fun (_,_,t) -> term t) bs
  | Oper(_,vs,l)   ->
     List.iter valu vs; Option.iter (fun (t,f) -> valu t; valu f) l
  | Clock(z,s)     -> valu z; valu s
  | Nat(v,z,s)     -> valu v; valu z; valu s
  | Prnt _ | Fail _ -> ()

let iter_valu ~term ~valu v = match v with
  | Lam l           -> term l.body
  | Con(_,_,Some v) -> valu v
  | Rec(_,fs)       -> List.iter (fun (_,v) -> valu v) fs
  | _               -> ()

let size t =
  let n = ref 0 in
  let rec term t = incr n; iter ~term ~valu t
  and valu v = incr n; iter_valu ~term ~valu v in
  term t; !n

(** Is there a case analysis on this variable ? *)
let tests x t =
  let res = ref false in
  let rec term t =
    (match t with Case(_,Var y,_) when y.id = x.id -> res := true | _ -> ());
    iter ~term ~valu t
  and valu v = iter_valu ~term ~valu v in
  term t; !res

(** {5 Copies} *)

type state =
  { info    : info
  ; origin  : (Flow.t, Flow.t) Hashtbl.t      (** nodes of the copies *)
  ; links   : (Flow.t, Flow.t) Hashtbl.t      (** applications of a known function *)
  ; direct  : (Flow.t, unit) Hashtbl.t        (** the same applications *)
  ; own     : (Flow.t, unit) Hashtbl.t        (** functions only called by [links] *)
  ; copies  : (string * (int * string) list, glob) Hashtbl.t
  ; lifted  : (lam * glob) list ref           (** closed functions given as arguments *)
  ; todo    : glob Queue.t
  ; total   : int ref }

let origin st k = try Hashtbl.find st.origin k with Not_found -> k

let new_node st k =
  let id (f,p,_) = (f, p, max_int - new_id ()) in
  let k' = match k with
    | Flow.Lam p     -> Flow.Lam (id p)
    | Flow.App (p,f) -> Flow.App (id p, f)
    | _              -> k
  in
  if k' <> k then Hashtbl.add st.origin k' (origin st k); k'

let rec copy_valu st env v = match v with
  | Var x        -> (try List.assoc x.id env with Not_found -> v)
  | Lam l        -> Lam (copy_lam st env l)
  | Con(k,n,arg) -> Con(k, n, Option.map (copy_valu st env) arg)
  | Rec(k,fs)    ->
     let v' = Rec(k, List.map (fun (i,v) -> (i, copy_valu st env v)) fs) in
     let updates = st.info.updates in
     (match List.assq_opt v !updates with
      | Some x -> updates := (v', copy_var env x) :: !updates
      | None   -> ());
     v'
  | Glob _ | Num _ | Unit -> v

and copy_var env x = match List.assoc_opt x.id env with
  | Some (Var y) -> y
  | _            -> x

and copy_lam st env l =
  let y = new_var l.arg.name in
  let body = copy st ((l.arg.id, Var y) :: env) l.body in
  { l with node = new_node st l.node; arg = y; body; fvs = None }

and copy st env t =
  let valu = copy_valu st env and term = copy st env in
  let bind (x : var) = let y = new_var x.name in (y, (x.id, Var y) :: env) in
  match t with
  | Valu v       -> Valu (valu v)
  | Appl(t,l)    ->
     Appl(term t, List.map (fun (k,u) -> (new_node st k, term u)) l)
  | Let(x,t,u)   -> let (y,env) = bind x in Let(y, term t, copy st env u)
  | Fix(x,v)     -> let (y,env) = bind x in Fix(y, copy_valu st env v)
  | Save l       -> Save (copy_lam st env l)
  | Delm l       -> Delm (copy_lam st env l)
  | Rest(x,t)    -> Rest(copy_var env x, term t)
  | Proj(k,v,l)  -> Proj(k, valu v, l)
  | Case(k,v,bs) ->
     let branch (c,x,t) = let (y,env) = bind x in (c, y, copy st env t) in
     (match valu v with
      | Con(Flow.Con(_,c), _, None) when List.exists (fun (d,_,_) -> c = d) bs ->
         let (_,x,t) = List.find (fun (d,_,_) -> c = d) bs in
         let (y,env) = bind x in Let(y, Valu Unit, copy st env t)
      | v -> Case(k, v, List.map branch bs))
  | Oper(o,vs,l) ->
     Oper(o, List.map valu vs, Option.map (fun (t,f) -> (valu t, valu f)) l)
  | Clock(z,s)   -> Clock(valu z, valu s)
  | Nat(v,z,s)   -> Nat(valu v, valu z, valu s)
  | Prnt _ | Fail _ -> t

let new_glob st g name l =
  let gname = Printf.sprintf "%s_%d" name (new_id ()) in
  let g' = { g with gname; gterm = Valu(Lam l); gconst = Some (clos_expr l) } in
  st.info.defs := g' :: !(st.info.defs); g'

(** The argument that replaces a variable, with a name, if it is worth copying. *)
let known st g def (l : lam) u = match u with
  | Valu(Glob h as v) when definition h <> None   -> Some (h.gname, v)
  | Valu(Con(Flow.Con(_,c),_,None) as v)
       when tests l.arg def.body                  -> Some (c, v)
  | Valu(Lam f) when f.laz = NoLz && closed f     ->
     let h = try List.assq f !(st.lifted) with Not_found ->
       let h = new_glob st g (ascii f.fun_name ^ "_fun") f in
       st.lifted := (f,h) :: !(st.lifted); Queue.add h st.todo; h
     in
     Some (h.gname, Glob h)
  | _                                             -> None

(** The copy of [g] for some arguments. The other ones remain. *)
let specialise st g def consts =
  let key = (g.gname, List.map (fun (i,(n,_)) -> (i,n)) consts) in
  try Some (Hashtbl.find st.copies key) with Not_found ->
    let nb = size def.body in
    if nb > !max_size || !(st.total) + nb > !max_total then None else
      begin
        st.total := !(st.total) + nb;
        let env = match def.self with Some x -> [(x.id, Glob g)] | None -> [] in
        let rec fn i env ls = match ls with
          | []    -> copy st env def.body
          | l::ls ->
             match List.assoc_opt i consts with
             | Some (_,v) -> fn (i+1) ((l.arg.id, v) :: env) ls
             | None       ->
                let y = new_var l.arg.name in
                let body = fn (i+1) ((l.arg.id, Var y) :: env) ls in
                let node = new_node st l.node in
                Hashtbl.add st.own node ();
                Valu(Lam { l with node; arg = y; body; fvs = None })
        in
        match fn 0 env def.chain with
        | Valu(Lam l) ->
           l.fun_name <- l.fun_name ^ "_copy";
           let g' = new_glob st g (ascii l.fun_name) l in
           Hashtbl.add st.copies key g'; Queue.add g' st.todo; Some g'
        | _           -> None
      end

(** {5 Calls of the copies} *)

let rec visit st t =
  let term = visit st and valu = visit_valu st in
  match t with
  | Appl(t,args) ->
     let args = List.map (fun (k,u) -> (k, term u)) args in
     (match t with
      | Valu(Glob g) -> call st g args
      | _            -> Appl(term t, args))
  | Valu v       -> Valu (valu v)
  | Let(x,t,u)   -> Let(x, term t, term u)
  | Fix(x,v)     -> Fix(x, valu v)
  | Save l       -> Save { l with body = term l.body; fvs = None }
  | Delm l       -> Delm { l with body = term l.body; fvs = None }
  | Rest(x,t)    -> Rest(x, term t)
  | Case(k,v,bs) -> Case(k, valu v, List.map (fun (c,x,t) -> (c, x, term t)) bs)
  | Proj _ | Oper _ | Clock _ | Nat _ | Prnt _ | Fail _ -> t

(* The records given by the user for an update are found by their address. *)
and visit_valu st v = match v with
  | Lam l           -> Lam { l with body = visit st l.body; fvs = None }
  | Con(k,n,Some w) -> let w' = visit_valu st w in if w == w' then v else Con(k, n, Some w')
  | Rec(k,fs)       ->
     let fs' = List.map (fun (i,v) -> (i, visit_valu st v)) fs in
     if List.for_all2 (fun (_,v) (_,w) -> v == w) fs fs' then v else
       let v' = Rec(k,fs') in
       let updates = st.info.updates in
       Option.iter (fun x -> updates := (v',x) :: !updates) (List.assq_opt v !updates);
       v'
  | _               -> v

and call st g args = match definition g with
  | None     -> Appl(Valu(Glob g), args)
  | Some def ->
     let nb = List.length def.chain in
     let consts =
       if List.length args < nb then [] else
         let fn i l = Option.map (fun c -> (i,c)) (known st g def l (snd (List.nth args i))) in
         List.filter_map (fun c -> c) (List.mapi fn def.chain)
     in
     (* a function must keep an argument *)
     let consts = if List.length consts = nb then List.tl consts else consts in
     let copy = if consts = [] then None else specialise st g def consts in
     let (g, def, args) = match copy with
       | None    -> (g, def, args)
       | Some g' ->
          (g', Option.get (definition g'),
           List.filteri (fun i _ -> not (List.mem_assoc i consts)) args)
     in
     let rec link ls args = match (ls, args) with
       | (l::ls, (k,u)::args) ->
          let k = new_node st k in
          Hashtbl.add st.links l.node k; Hashtbl.add st.direct k ();
          (k,u) :: link ls args
       | _                    -> args
     in
     Appl(Valu(Glob g), link def.chain args)

(** {5 Whole program} *)

(** Definitions used by some of them. *)
let reachable defs =
  let seen = Hashtbl.create 101 in
  let rec glob g =
    if not (Hashtbl.mem seen g.gname) then
      (Hashtbl.add seen g.gname (); term g.gterm)
  and term t = iter ~term ~valu t
  and valu v = match v with
    | Glob g -> glob g
    | _      -> iter_valu ~term ~valu v
  in
  List.iter glob defs;
  fun g -> Hashtbl.mem seen g.gname

let run : info -> info = fun info ->
  let tbl () = Hashtbl.create 101 in
  let st = { info; origin = tbl (); links = tbl (); direct = tbl (); own = tbl (); copies = tbl ()
           ; lifted = ref []; todo = Queue.create (); total = ref 0 } in
  let used = reachable (List.filter (fun g -> definition g = None) !(info.defs)) in
  let roots = List.filter (fun g -> definition g = None || not (used g)) !(info.defs) in
  List.iter (fun g -> Queue.add g st.todo) (List.rev !(info.defs));
  while not (Queue.is_empty st.todo) do
    let g = Queue.pop st.todo in g.gterm <- visit st g.gterm
  done;
  info.defs := List.filter (reachable roots) !(info.defs);
  (* the functions and the applications which remain *)
  let (lams, apps) = (tbl (), tbl ()) in
  let rec term t =
    (match t with
     | Appl(_,args) ->
        let n = List.length args in
        List.iteri (fun i (k,_) -> Hashtbl.add apps k (n - i)) args
     | _            -> ());
    iter ~term ~valu t
  and valu v =
    (match v with Lam l -> Hashtbl.add lams l.node l | _ -> ());
    iter_valu ~term ~valu v
  in
  List.iter (fun g -> term g.gterm) !(info.defs);
  (* an application of a copy may use the same functions as the original one *)
  let same = Hashtbl.create 101 in
  Hashtbl.iter (fun k _ ->
    if not (Hashtbl.mem st.direct k) then Hashtbl.replace same (origin st k, k) ()) apps;
  let by_origin = Hashtbl.create 101 in
  Hashtbl.iter (fun (o,k) () -> Hashtbl.add by_origin o k) same;
  let users k = match k with
    | Flow.Lam _ ->
       let fn u = match u with
         | Flow.App _ -> Hashtbl.find_all by_origin u
         | _          -> [u]
       in
       Hashtbl.find_all st.links k
       @ (if Hashtbl.mem st.own k then [] else
            List.concat_map fn (info.users (origin st k)))
    | _          -> info.users k
  in
  { info with users; lams; apps }

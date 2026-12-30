(** Nesting of values and live code, computed from the terms and the flow graph.
    The body of a function, the fields of a record, the argument of a constructor
    and the branches of a case analysis are accessible from the root only if the
    flow graph links the node which holds them to an accessible node. *)

open Extra
open Bindlib
open Ast
open Eval

(** Terms evaluated in the current file, and used as roots. *)
let roots : e_term list ref = ref []

let eval : e_term -> e_valu = fun t ->
  if !Flow.check then roots := t :: !roots;
  Flow.record eval t

(** Values are duplicated when files are loaded, but not their position. *)
let value_id : value -> Flow_data.def = fun d ->
  (d.value_name.elt, Flow.loc d.value_name.pos)

let is_unit = function VReco(_,m) -> A.length m = 0 | _ -> false

(** Terms that we do not need to evaluate when their result is not used: they only call
    functions without effects, for the applications that satisfy [pure]. *)
let rec erasable : (Flow.t -> bool) -> e_term -> bool = fun pure t ->
  let erasable = erasable pure in
  match t with
  | TValu _ | TProj _ | TOper _  -> true
  | TAppl(_,TValu(VLAbs(_,b)),u) -> erasable u && erasable (snd (unbind b))
  | TAppl(k,t,u)                 -> pure k && erasable t && erasable u
  | TFrce(k,t)                   -> pure k && erasable t
  | TCase(_,_,m)                 ->
     A.for_all (fun _ b -> erasable (snd (unbind b))) m
  | _                            -> false

(** Definitions, given by their name and position. *)
type defs = (Flow_data.def, unit) Hashtbl.t

(** Applications of functions without effects. The effects come from the typing, except
    [print] and the clock: we search the functions that may use them, or call another one that
    may. The edges must be the ones of all the definitions which are found here. *)
let pure_calls : (defs -> (Flow.t * Flow.t) list) -> (value -> e_term) -> e_term list
    -> Flow.t -> bool =
  fun edges def roots ->
  let lams = ref [] in
  let calls = Hashtbl.create 1001 in (* functions around each application *)
  let bad = Hashtbl.create 101 in    (* functions that print, or read the clock *)
  let defs = Hashtbl.create 101 in
  let rec valu fs v = match v with
    | VVari _ | VScis | VNumb _ -> ()
    | VArry(_,_,t) -> Array.iter (valu fs) t
    | VLAbs(k,b)      -> func k; term [k] (snd (unbind b))
    | VLazy(k,_,r)    ->
       func k; (match !r with Frz t -> term [k] t | Val v -> valu [k] v)
    | VCons(_,_,v)    -> valu fs v
    | VReco(_,m)      -> A.iter (fun _ v -> valu fs v) m
    | VVdef(d)        ->
       let id = value_id d in
       if not (Hashtbl.mem defs id) then (Hashtbl.add defs id (); term [] (def d))
  and func k = lams := k :: !lams
  and call fs k = List.iter (fun f -> Hashtbl.add calls k f) fs
  and term fs t = match t with
    | TVari _           -> ()
    | TOper(_,Prim.Array (Prim.Init | Prim.Map),l,p) ->
       call fs (Flow.App(p,"array")); List.iter (valu fs) l
    | TOper(_,_,l,_)    -> List.iter (valu fs) l
    | TValu v           -> valu fs v
    (* the body of a redex is a part of the function around it *)
    | TAppl(k,TValu(VLAbs(l,b)),u) ->
       call fs k; func l; term (l::fs) (snd (unbind b)); term fs u
    | TAppl(k,t,u)      -> call fs k; term fs t; term fs u
    | TFrce(k,t)        -> call fs k; term fs t
    | TDelm t           -> term fs t
    | TFixY b           -> valu fs (snd (unbind b))
    | TMAbs b           -> term fs (snd (unbind b))
    | TName(s,t)        -> stac fs s; term fs t
    | TProj(_,v,_)      -> valu fs v
    | TCase(_,v,m)      -> valu fs v; A.iter (fun _ b -> term fs (snd (unbind b))) m
    (* each number of the clock depends on the ones that were read before *)
    | TPrnt _ | TClck _ -> List.iter (fun k -> Hashtbl.replace bad k ()) fs
  and stac fs s = match s with
    | SVari _ | SEpsi -> ()
    | SPush(k,v,s)    -> call fs k; valu fs v; stac fs s
    | SFram(k,t,s)    -> call fs k; term fs t; stac fs s
  in
  List.iter (term []) roots;
  let edges = edges defs in
  let users = Flow.users edges in
  let pure = Hashtbl.create 1001 in
  List.iter (fun (f,g) -> if g = Flow.Pure then Hashtbl.replace pure f ()) edges;
  let funs = Hashtbl.create 1001 in  (* functions of each application *)
  List.iter (fun k -> List.iter (fun u -> Hashtbl.add funs u k) (users k)) !lams;
  let todo = Queue.create () in
  Hashtbl.iter (fun k () -> Queue.add k todo) bad;
  while not (Queue.is_empty todo) do
    let mark f =
      if not (Hashtbl.mem bad f) then (Hashtbl.add bad f (); Queue.add f todo)
    in
    let fn u = List.iter mark (Hashtbl.find_all calls u) in
    List.iter fn (users (Queue.pop todo))
  done;
  fun k ->
    let fs = Hashtbl.find_all funs k in
    fs <> [] && List.for_all (fun f -> Hashtbl.mem pure f && not (Hashtbl.mem bad f)) fs

(** Is it the argument of [update] ? *)
let is_young b = Bindlib.binder_name b = Flow.update_young
let is_update b = Bindlib.binder_name b = Flow.update || is_young b

(** Branches of a case analysis, without the impossible ones. *)
let branches m =
  List.filter (fun (_,b) -> match snd (unbind b) with TValu VScis -> false | _ -> true)
    (A.fold (fun c b l -> (c,b) :: l) m [])

type t =
  { nodes : (Flow.t, unit) Hashtbl.t (** accessible nodes *)
  ; defs  : (Flow_data.def, unit) Hashtbl.t (** accessible definitions *)
  ; parts : (Flow.t * string, bool) Hashtbl.t
  (** is this part of the node accessible ? *)
  ; sons  : (Flow.t * string, Flow.t) Hashtbl.t
  (** Constructions of values and variables inside another construction, for each
      field. For a function, these are the variables of its closure. A value which
      flows to a variable is also a son of the parents of the variable. *) }

(** [def] gives the term used for the values already defined. *)
let compute : (Flow.t -> bool) -> (Flow.t -> Flow.t list) -> (value -> e_term)
    -> e_term list -> t =
  fun pure users_of def roots ->
  let res = { nodes = Hashtbl.create 1001 ; defs = Hashtbl.create 101
            ; parts = Hashtbl.create 1001
            ; sons = Hashtbl.create 1001 } in
  let todo = Queue.create () in
  (* the parts are visited later, and only once *)
  let part k name f =
    let key = (k, name) in
    if not (Hashtbl.mem res.parts key) then Hashtbl.add res.parts key false;
    let first = ref true in
    fun () ->
      if !first then
        begin
          first := false;
          Hashtbl.replace res.parts key true;
          Queue.add f todo
        end
  in
  (* what to do for each accessible node, when linked to the given node *)
  let makes : (Flow.t, Flow.t -> unit) Hashtbl.t = Hashtbl.create 1001 in
  let users : (Flow.t, Flow.t -> unit) Hashtbl.t = Hashtbl.create 1001 in
  (* accessible functions, records and constructors that may reach a node *)
  let sources : (Flow.t, Flow.t) Hashtbl.t = Hashtbl.create 1001 in
  (* accessible nodes that they may reach *)
  let reached : (Flow.t, Flow.t list) Hashtbl.t = Hashtbl.create 1001 in
  let make k f =
    if not (Hashtbl.mem res.nodes k) then
      begin
        Hashtbl.add res.nodes k ();
        let fn u =
          Hashtbl.add sources u k;
          List.iter (fun g -> g k) (Hashtbl.find_all users u)
        in
        let us = users_of k in
        List.iter fn us;
        Hashtbl.add reached k (List.filter (Hashtbl.mem res.nodes) us)
      end;
    Hashtbl.add makes k f;
    List.iter f (Hashtbl.find reached k)
  in
  let user k f =
    let first = not (Hashtbl.mem res.nodes k) in
    Hashtbl.replace res.nodes k ();
    Hashtbl.add users k f;
    let fn m =
      f m;
      if first then
        begin
          Hashtbl.replace reached m (k :: Hashtbl.find reached m);
          List.iter (fun g -> g k) (Hashtbl.find_all makes m)
        end
    in
    List.iter fn (Hashtbl.find_all sources k)
  in
  (* variables, with the functions around their binder *)
  let vars : (int, Flow.t * Flow.t list) Hashtbl.t = Hashtbl.create 1001 in
  let unbind fs x b =
    let (y, t) = unbind b in
    Hashtbl.replace vars (uid_of y) (x, fs);
    Hashtbl.replace res.nodes x ();
    t
  in
  (* the value of a variable is only needed if the variable is used *)
  let needed : (Flow.t, unit) Hashtbl.t = Hashtbl.create 1001 in
  let waiting : (Flow.t, unit -> unit) Hashtbl.t = Hashtbl.create 1001 in
  let need x =
    if not (Hashtbl.mem needed x) then
      begin
        Hashtbl.add needed x ();
        List.iter (fun f -> f ()) (Hashtbl.find_all waiting x)
      end
  in
  let when_needed x f = if Hashtbl.mem needed x then f () else Hashtbl.add waiting x f in
  let son k l v =
    let s = match v with
      | VVari(x) -> fst (Hashtbl.find vars (uid_of x))
      | _        -> node v
    in
    if s <> Flow.Non && not (List.mem s (Hashtbl.find_all res.sons (k,l))) then
      Hashtbl.add res.sons (k,l) s
  in
  (* [fs] contains the functions around the value or term *)
  let rec valu : Flow.t list -> e_valu -> unit = fun fs v ->
    match v with
    | VVari(x)      ->
       let (y, gs) = Hashtbl.find vars (uid_of x) in
       need y;
       let rec fn fs = match fs with
         | k::fs' when fs != gs -> son k "closure" v; fn fs'
         | _                    -> ()
       in
       fn fs
    | VLAbs(k,b)    ->
       let fs = k :: fs in
       let body () = term fs (unbind fs (Flow.var k "") b) in
       let body = part k "body" body in
       make k (fun _ -> body ())
    | VLazy(k,_,r)  ->
       let body () = match !r with
         | Frz t -> term (k :: fs) t
         | Val v -> valu (k :: fs) v
       in
       let body = part k "body" body in
       make k (fun _ -> body ())
    | VCons(k,c,v)  ->
       if is_unit v then make k ignore else
       let arg = part k c (fun () -> valu fs v) in
       son k c v;
       make k (function
           | Flow.Cas _ as u -> when_needed (Flow.var u c) arg
           | _               -> ())
    | VReco(k,m)    ->
       let m = A.mapi (fun l v -> son k l v; part k l (fun () -> valu fs v)) m in
       make k (function Flow.Prj(_,l) -> A.find l m () | _ -> ())
    | VVdef(d)      ->
       let id = value_id d in
       if not (Hashtbl.mem res.defs id) then
         begin
           Hashtbl.add res.defs id ();
           term [] (def d)
         end
    | VScis
    | VNumb _       -> ()
    | VArry(_,_,t)  -> Array.iter (valu fs) t
  and term : Flow.t list -> e_term -> unit = fun fs t ->
    match t with
    | TVari(_)      -> ()
    | TValu(v)      -> valu fs v
    | TAppl(k,t,u)  ->
       let arg = part k "arg" (fun () -> term fs u) in
       let update = match t with TValu(VLAbs(_,b)) -> is_update b | _ -> false in
       if update || not (erasable pure u) then arg ();
       user k (function
           | Flow.Lam _ as f -> when_needed (Flow.var f "") arg
           | _               -> ());
       term fs t
    | TFrce(k,t)    -> user k ignore; term fs t
    | TDelm(t)      -> term fs t
    | TFixY(b)      -> valu fs (snd (Bindlib.unbind b))
    | TMAbs(b)      -> term fs (snd (Bindlib.unbind b))
    | TName(s,t)    -> stac fs s; term fs t
    | TProj(k,v,_)  -> user k ignore; valu fs v
    | TCase(k,v,m)  ->
       let fn (c,b) = (c, part k c (fun () -> term fs (unbind fs (Flow.var k c) b))) in
       let m = List.map fn (branches m) in
       let test = part k "test" (fun () ->
         user k (function
             | Flow.Con(_,c) -> (try List.assoc c m () with Not_found -> ())
             | _             -> ());
         valu fs v)
       in
       begin
         match m with
         | [(c,f)] -> f (); when_needed (Flow.var k c) test (* there is nothing to test *)
         | _       -> test ()
       end
    | TPrnt(_)      -> ()
    | TOper(_,Prim.To_nat,l,_) -> valu fs (succ zero); List.iter (valu fs) l;
       son (Flow.clock "S") "S" (succ zero)
    | TOper(_,Prim.Array o,l,p) ->
       if o = Prim.Init || o = Prim.Map then user (Flow.App(p,"array")) ignore;
       List.iter (valu fs) l;
       if o = Prim.In then test p
    | TOper(_,_,l,p) -> List.iter (valu fs) l; test p
    | TClck(v)      ->
       valu fs v; (* two values must not have the same number *)
       valu fs (succ zero);
       son (Flow.clock "S") "S" (succ zero)
  and test : Flow.loc -> unit = fun p ->
    make (Flow.Con(p,"true")) ignore; make (Flow.Con(p,"false")) ignore
  and stac : Flow.t list -> e_stac -> unit = fun fs s ->
    match s with
    | SVari(_)      -> ()
    | SEpsi         -> ()
    | SPush(k,v,s)  -> user k ignore; valu fs v; stac fs s
    | SFram(k,t,s)  -> user k ignore; term fs t; stac fs s
  in
  List.iter (term []) roots;
  while not (Queue.is_empty todo) do Queue.pop todo () done;
  res

(** Links between accessible nodes. *)
let links : (Flow.t -> Flow.t list) -> t -> (Flow.t * Flow.t) list =
  fun users live ->
    let fn k () l =
      let us = List.filter (Hashtbl.mem live.nodes) (users k) in
      List.fold_left (fun l u -> (k,u) :: l) l us
    in
    Hashtbl.fold fn live.nodes []

(** To call at the end of a file: test the graphs and the layout with what was
    recorded during the evaluation, and forget it. *)
let check : Flow_data.edges -> unit = fun edges ->
  let edges = List.concat_map snd edges in
  List.iter (fun (f,g) -> Flow.(log_flw "%a -> %a" print f print g)) edges;
  if !Flow.check && !roots <> [] then
    begin
      let users = Flow.users edges in
      let def d = TValu(Lazy.force d.value_eval) in
      let pure = pure_calls (fun _ -> edges) def !roots in
      let live = compute pure users def !roots in
      let dead (k, c) b l = if b then l else (k, c) :: l in
      let dead = List.sort compare (Hashtbl.fold dead live.parts []) in
      List.iter (fun (k,c) -> Flow.(log_flw "%a: %s is dead" print k c)) dead;
      let layout = Layout.compute (links users live) in
      Layout.log layout;
      let is_live (f,u) = Hashtbl.mem live.nodes f && Hashtbl.mem live.nodes u in
      let uses = List.of_seq (Hashtbl.to_seq_keys Flow.uses) in
      Layout.check layout (List.filter is_live uses);
      Flow.check_uses users (Hashtbl.mem live.nodes)
        (Hashtbl.find_all live.sons)
    end;
  roots := []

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
let compute : (Flow.t -> Flow.t list) -> (value -> e_term) -> e_term list -> t =
  fun users_of def roots ->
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
       let (_, gs) = Hashtbl.find vars (uid_of x) in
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
       make k (fun _ -> arg ())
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
    | VScis         -> ()
  and term : Flow.t list -> e_term -> unit = fun fs t ->
    match t with
    | TVari(_)      -> ()
    | TValu(v)      -> valu fs v
    | TAppl(k,t,u)  -> user k ignore; term fs t; term fs u
    | TFrce(k,t)    -> user k ignore; term fs t
    | TDelm(t)      -> term fs t
    | TFixY(b)      -> valu fs (snd (Bindlib.unbind b))
    | TMAbs(b)      -> term fs (snd (Bindlib.unbind b))
    | TName(s,t)    -> stac fs s; term fs t
    | TProj(k,v,_)  -> user k ignore; valu fs v
    | TCase(k,v,m)  ->
       let fn c b = part k c (fun () -> term fs (unbind fs (Flow.var k c) b)) in
       let m = A.mapi fn m in
       user k (function
           | Flow.Con(_,c) -> (try A.find c m () with Not_found -> ())
           | _             -> ());
       valu fs v
    | TPrnt(_)      -> ()
    | TClck(_)      ->
       valu fs (succ zero);
       son (Flow.clock "S") "S" (succ zero)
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
      let live = compute users def !roots in
      let dead (k, c) b l = if b then l else (k, c) :: l in
      let dead = List.sort compare (Hashtbl.fold dead live.parts []) in
      List.iter (fun (k,c) -> Flow.(log_flw "%a: %s is dead" print k c)) dead;
      let layout = Layout.compute (links users live) in
      Layout.log layout;
      Layout.check layout (List.of_seq (Hashtbl.to_seq_keys Flow.uses));
      Flow.check_uses users (Hashtbl.mem live.nodes)
        (Hashtbl.find_all live.sons)
    end;
  roots := []

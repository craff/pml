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

let eval : term -> e_valu = fun t ->
  (* another copy: the evaluation changes the suspensions *)
  if !Flow.check then roots := Erase.term_erasure t :: !roots;
  Flow.record eval (Erase.term_erasure t)

(** Values are duplicated when files are loaded, but not their position. *)
let value_id : value -> Flow_data.def = fun d ->
  (d.value_name.elt, Flow.loc d.value_name.pos)

let is_unit = function VReco(_,m) -> A.length m = 0 | _ -> false

(** Terms that we do not need to evaluate when their result is not used: they only call
    functions without effects, for the applications that satisfy [pure]. *)
let rec erasable : (Flow.t -> bool) -> e_term -> bool = fun pure t ->
  let erasable = erasable pure in
  match t with
  | TOper(_,Prim.Extern e,_,_)   -> not e.nondet
  | TOper(_,Prim.(Array Modify),_,_) -> false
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
    [print]: we search the functions that may use it, or call another one that may. The edges must be the ones of all the definitions which are found here. *)
let pure_calls : (defs -> (Flow.t * Flow.t) list) -> (value -> e_term) -> e_term list
    -> Flow.t -> bool =
  fun edges def roots ->
  let lams = ref [] in
  let calls = Hashtbl.create 1001 in (* functions around each application *)
  let bad = Hashtbl.create 101 in    (* functions that print *)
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
    | TClck _           -> ()
    | TPrnt _           -> List.iter (fun k -> Hashtbl.replace bad k ()) fs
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
  let todo = Queue.create () in
  Hashtbl.iter (fun k () -> Queue.add k todo) bad;
  let seen = Hashtbl.create 101 in
  while not (Queue.is_empty todo) do
    let mark f =
      if not (Hashtbl.mem bad f) then (Hashtbl.add bad f (); Queue.add f todo)
    in
    let us = users (Queue.pop todo) in
    if not (Hashtbl.mem seen us.id) then
      begin
        Hashtbl.add seen us.id ();
        List.iter (fun u -> List.iter mark (Hashtbl.find_all calls u)) us.all
      end
  done;
  (* are all the functions of each application without effects ? *)
  let good = Hashtbl.create 1001 and seen = Hashtbl.create 101 in
  let add k =
    let us = users k and ok = Hashtbl.mem pure k && not (Hashtbl.mem bad k) in
    if not (Hashtbl.mem seen (us.id, ok)) then
      begin
        Hashtbl.add seen (us.id, ok) ();
        let fn u = Hashtbl.replace good u (ok && Hashtbl.find_opt good u <> Some false) in
        List.iter fn us.all
      end
  in
  List.iter add !lams;
  fun k -> Hashtbl.find_opt good k = Some true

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

(** [def] gives the term used for the values already defined. With [~all:true], nothing is
    erased, even if it is not used, as in the evaluation. *)
let compute : ?all:bool -> (Flow.t -> bool) -> (Flow.t -> Flow.users) -> (value -> e_term)
    -> e_term list -> t =
  fun ?(all=false) pure users_of def roots ->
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
  (* something to do once, when the event with the given name happens *)
  let events () =
    let past = Hashtbl.create 1001 and waiting = Hashtbl.create 1001 in
    let fire e =
      if not (Hashtbl.mem past e) then
        begin
          Hashtbl.add past e ();
          let fs = Hashtbl.find_all waiting e in
          while Hashtbl.mem waiting e do Hashtbl.remove waiting e done;
          List.iter (fun f -> f ()) fs
        end
    in
    (fire, fun e f -> if Hashtbl.mem past e then f () else Hashtbl.add waiting e f)
  in
  (* A value of a class, and what uses it, are linked by the name of a constructor or of a
     field, or by "" for a function. [given] (resp. [taken]) are the names of the accessible
     values of each class (resp. of each user). *)
  let given = Hashtbl.create 1001 and taken = Hashtbl.create 1001 in
  (* accessible classes that may reach a user, and the converse *)
  let sources = Hashtbl.create 1001 and reached = Hashtbl.create 1001 in
  let (fire_used, when_used) = events () in
  let (fire_source, when_source) = events () in
  let give (us : Flow.users) name =
    if not (List.mem name (Hashtbl.find_all given us.id)) then
      begin
        Hashtbl.add given us.id name;
        List.iter (fun u -> fire_source (u, name)) us.all
      end
  in
  let take u name =
    if not (List.mem name (Hashtbl.find_all taken u)) then
      begin
        Hashtbl.add taken u name;
        List.iter (fun id -> fire_used (id, name)) (Hashtbl.find_all sources u)
      end
  in
  (* the value [k] is accessible *)
  let make k =
    let us = users_of k in
    Hashtbl.replace res.nodes k ();
    if not (Hashtbl.mem reached us.id) then
      begin
        Hashtbl.add reached us.id ();
        let fn u =
          Hashtbl.add sources u us.id;
          List.iter (fun name -> fire_used (us.id, name)) (Hashtbl.find_all taken u)
        in
        List.iter fn us.all
      end;
    us
  in
  let user k = Hashtbl.replace res.nodes k () in
  (* the value of a variable is only needed if the variable is used *)
  let (need, when_needed) = events () in
  (* variables, with the functions around their binder *)
  let vars : (int, Flow.t * Flow.t list) Hashtbl.t = Hashtbl.create 1001 in
  let unbind fs x b =
    let (y, t) = unbind b in
    Hashtbl.replace vars (uid_of y) (x, fs);
    if all then need x;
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
       let us = make k in
       when_needed (Flow.var k "") (fun () -> give us "");
       when_used (us.id, "") (part k "body" body)
    | VLazy(k,l,r)  ->
       let body () = match !r with
         | Frz t -> term (k :: fs) t
         | Val v -> valu (k :: fs) v
       in
       if all && l = Parallel then body ();
       when_used ((make k).id, "") (part k "body" body)
    | VCons(k,c,v)  ->
       let us = make k in
       give us c;
       if not (is_unit v) then
         begin
           son k c v;
           when_used (us.id, c) (part k c (fun () -> valu fs v))
         end
    | VReco(k,m)    ->
       let id = (make k).id in
       A.iter (fun l v -> son k l v; when_used (id, l) (part k l (fun () -> valu fs v))) m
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
       if all || update || not (erasable pure u) then arg ();
       user k; take k "";
       when_source (k, "") arg;
       term fs t
    | TFrce(k,t)    -> user k; take k ""; term fs t
    | TDelm(t)      -> term fs t
    | TFixY(b)      -> valu fs (snd (Bindlib.unbind b))
    | TMAbs(b)      -> term fs (snd (Bindlib.unbind b))
    | TName(s,t)    -> stac fs s; term fs t
    | TProj(k,v,l)  -> user k; take k l; valu fs v
    | TCase(k,v,m)  ->
       let fn (c,b) = (c, part k c (fun () -> term fs (unbind fs (Flow.var k c) b))) in
       let m = List.map fn (branches m) in
       let test = part k "test" (fun () ->
         user k;
         List.iter (fun (c,_) -> when_needed (Flow.var k c) (fun () -> take k c)) m;
         List.iter (fun (c,f) -> when_source (k, c) f) m;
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
       if o = Prim.Init || o = Prim.Map then
         (let k = Flow.App(p,"array") in user k; take k "");
       List.iter (valu fs) l;
       if o = Prim.In then test p
    | TOper(_,_,l,p) -> List.iter (valu fs) l; test p
    | TClck(v)      ->
       valu fs v; (* two values must not have the same number *)
       valu fs (succ zero);
       son (Flow.clock "S") "S" (succ zero)
  and test : Flow.loc -> unit = fun p ->
    List.iter (fun c -> give (make (Flow.Con(p,c))) c) ["true"; "false"]
  and stac : Flow.t list -> e_stac -> unit = fun fs s ->
    match s with
    | SVari(_)      -> ()
    | SEpsi         -> ()
    | SPush(k,v,s)  -> user k; take k ""; valu fs v; stac fs s
    | SFram(k,t,s)  -> user k; take k ""; term fs t; stac fs s
  in
  List.iter (term []) roots;
  while not (Queue.is_empty todo) do Queue.pop todo () done;
  res

(** Links between the records and the projections, and between the constructors and the case
    analyses. In a class, we only keep one link for each user and one for each pair of a value
    and a label: all these values have the same labels, and all these users the same
    constructors. *)
let links : (Flow.t -> int) -> (Flow.t -> Flow.t list) -> Flow.t list -> (Flow.t * Flow.t) list =
  fun id users nodes ->
    let firsts = Hashtbl.create 1001 in
    let label u = match u with Flow.Prj(_,l) -> l | _ -> "" in
    let fn links k c used =
      let us = match Hashtbl.find_opt firsts (id k, c) with
        | Some us -> us
        | None    ->
           let us = List.filter used (users k) in
           let first l u = if List.exists (fun v -> label u = label v) l then l else u :: l in
           Hashtbl.add firsts (id k, c) (List.fold_left first [] us); us
      in
      List.fold_left (fun links u -> (k,u) :: links) links us
    in
    let fn links k = match k with
      | Flow.Con(_,c) -> fn links k (Some c) (function Flow.Cas _ -> true | _ -> false)
      | Flow.Rec _    -> fn links k None     (function Flow.Prj _ -> true | _ -> false)
      | _             -> links
    in
    List.fold_left fn [] nodes

(** The same for the accessible nodes. *)
let all_links : (Flow.t -> Flow.users) -> t -> (Flow.t * Flow.t) list = fun users live ->
  links (fun k -> (users k).id) (fun k -> List.filter (Hashtbl.mem live.nodes) (users k).all)
    (List.of_seq (Hashtbl.to_seq_keys live.nodes))

(** To call at the end of a file: test the graphs and the layout with what was
    recorded during the evaluation, and forget it. *)
let check : Flow_data.edges -> unit = fun edges ->
  let edges = List.concat_map snd edges in
  List.iter (fun (f,g) -> Flow.(log_flw "%a -> %a" print f print g)) edges;
  if !Flow.check && !roots <> [] then
    begin
      let users = Flow.users edges in
      let def d = Erase.term_erasure d.value_orig in
      let live = compute ~all:true (fun _ -> false) users def !roots in
      let dead (k, c) b l = if b then l else (k, c) :: l in
      let dead = List.sort compare (Hashtbl.fold dead live.parts []) in
      List.iter (fun (k,c) -> Flow.(log_flw "%a: %s is dead" print k c)) dead;
      let layout = Layout.compute (all_links users live) in
      Layout.log layout;
      let is_live (f,u) = Hashtbl.mem live.nodes f && Hashtbl.mem live.nodes u in
      let uses = List.of_seq (Hashtbl.to_seq_keys Flow.uses) in
      Layout.check layout (List.filter is_live uses);
      Flow.check_uses users (Hashtbl.mem live.nodes)
        (Hashtbl.find_all live.sons)
    end;
  roots := []

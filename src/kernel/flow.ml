(** Flow analysis for functions, records and constructors, computed by typing.
    Each arrow, product or sum type holds a node of a graph and an edge from [f]
    to [g] means that a value whose type has node [f] may be used with a type
    which has node [g]. *)

open Pacomb
module Eff = Effect
open Effect
open Output

let log_flw = Log.register 'w' (Some "flw") "flow of values"
let log_flw = Log.(log_flw.p)

(** Position in the source code: file name, first and last bytes. *)
type loc = string * int * int

type t =
  | Lam of loc (** type of a λ-abstraction *)
  | App of loc * string
  (** type of the function in an application. We add the name of the function,
      because an integer is written as many applications. *)
  | Rec of loc (** type of a record *)
  | Prj of loc * string (** type of the record in a projection *)
  | Con of loc * string (** type of a constructor *)
  | Cas of loc (** type of the value in a case analysis *)
  | Var of loc * string (** variable bound by a function or a case *)
  | Ann of loc (** arrow, product or sum written in a type *)
  | Non        (** empty record, or value which is not followed *)
  | Pure       (** functions linked to this node have no effect, except [print] *)
  | No_callcc  (** and these ones do not use continuations *)
  | Annot of string (** annotation of the code at a position [Ann], see [Annots] *)
  | Copy of t * int (** function or application in a copy made by the compiler *)

(** Without position, we always get a new node. *)
let loc : Pos.pos -> loc =
  let c = ref 0 in
  fun p ->
    if Pos.has_pos p then (Input.filename p.infos, p.offset_start, p.offset_end)
    else (incr c; ("", !c, 0))

(** Nodes with the same position are identified, which is safe. A λ-abstraction
    is identified by its variable. If this variable is not in the source, for instance in
    [t; u] which means [(fun _ { u }) t], we use the position [q] of the λ-abstraction. *)
let lam p q = Lam(loc (if Pos.has_pos p then p else q))
let app p f = App(loc p, f)
let reco p = Rec(loc p)

(** Name of the variable that contains [r] in [update r t]. *)
let update = "$update"

(** The same in [update young r t]. *)
let update_young = "$young"
let proj p l = Prj(loc p, l)
let cons p c = Con(loc p, c)
let case p = Cas(loc p)
let ann p = Ann(loc p)

(** Constructors of the numbers given by the clock, which are shared by all the uses of
    the axiom of choice, and their type. *)
let clock c = Con(("", -1, 0), c)
let clock_type = Ann("", -1, 0)

(** Variable bound by a λ-abstraction, or by a case for a given constructor. *)
let var f c = match f with
  | Lam l | Cas l -> Var(l, c)
  | _             -> Non

(** There is only one graph for the whole program. Edges are removed when typing
    backtracks, as the values of the unification variables. We do not use [Timed]: it
    goes back in time for each branch of a case analysis, and the edges of the other
    branches must be kept. *)
let edges : (t * t) list ref = ref []

let sub : t -> t -> unit = fun f g ->
  if f <> g && f <> Non && g <> Non then UTimed.(edges := (f,g) :: !edges)

(** The term at this position has an annotation for the compiler. *)
let annot : Pos.pos -> string -> unit = fun p a -> sub (ann p) (Annot a)

let eq : t -> t -> unit = fun f g -> sub f g; sub g f

(** Functions with their effects, which are only known at the end of the definition. *)
let effects : (t * Eff.t) list ref = ref []

let add_effects : t -> Eff.t -> unit = fun f e ->
  UTimed.(effects := (f,e) :: !effects)

let end_effects : unit -> unit = fun () ->
  let link node bad_effect =
    let bad = List.filter_map (fun (f,e) -> if bad_effect e then Some f else None) !effects in
    List.iter (fun (f,_) -> if not (List.mem f bad) then sub f node) !effects
  in
  link Pure (fun e -> has Loop e || has CallCC e || has NonDet e);
  link No_callcc (has CallCC);
  effects := []

(** Type variables are identified by the position of their quantifier. When two
    quantified types are equal, their variables are linked. *)
let links : (loc * loc) list ref = ref []

let link : Pos.pos -> Pos.pos -> unit = fun p q ->
  let (l, m) = (loc p, loc q) in
  if l <> m then UTimed.(links := (l,m) :: !links)

(** The node of the source. *)
let source : t -> t = function Copy(k,_) -> k | k -> k

let print : Format.formatter -> t -> unit = fun ch f ->
  let (k, (n,s,e)) = match source f with
    | Copy _    -> assert false
    | Lam l     -> ("λ", l)
    | App (l,f) -> ("@" ^ f, l)
    | Rec l     -> ("{}", l)
    | Prj (l,x) -> ("." ^ x ^ " ", l)
    | Con (l,c) -> (c ^ "[] ", l)
    | Cas l     -> ("case ", l)
    | Var (l,c) -> ("var " ^ c, l)
    | Ann l     -> ("type ", l)
    | Non       -> ("_", ("",0,0))
    | Pure      -> ("pure", ("",0,0))
    | No_callcc -> ("no callcc", ("",0,0))
    | Annot s   -> ("#" ^ s, ("",0,0))
  in
  if n = "" then Format.fprintf ch "%s?%d" k s
  else Format.fprintf ch "%s%s:%d-%d" k n s e

(** {5 Verification of the graph by evaluation}

    There are two sides, which are compared at the end.

    - What the graph allows, computed without any evaluation: [users f] gives all the
      nodes that may use the value [f], by following the edges. With it, [Live] computes
      what is accessible from the program, and which values are in the fields of the
      other ones ([sons]).

    - What really happened: with [--check-flow], the evaluation records each use in
      [uses], and each value found in a field in [found].

    [check_uses] tests that the second side is included in the first one: each recorded
    use must be in [users], between two accessible nodes, and each value that was found
    must be in [sons]. The compiler only needs the first side: the second one is only a
    test. *)

let check = ref false

(** Bound for the searches that stop when the same types are found again: number of
    unrolled fixpoints, of types for a recursive function and of rounds for the
    constraints on abstract types. *)
let limit = ref 10000

(** Applications, projections and case analyses performed by the evaluation. *)
let uses : (t * t, unit) Hashtbl.t = Hashtbl.create 1001

let recording = ref false

let use : t -> t -> unit = fun f a ->
  if !recording && f <> Non && a <> Non then Hashtbl.replace uses (f,a) ()

(** Values found in a field of a record or in the argument of a constructor. *)
let found : ((t * string) * t, unit) Hashtbl.t = Hashtbl.create 1001

let find : t -> string -> t -> unit = fun f l v ->
  if !recording && f <> Non && v <> Non then Hashtbl.replace found ((f,l),v) ()

(** Record the uses performed by the given evaluation. *)
let record : ('a -> 'b) -> 'a -> 'b = fun f x ->
  recording := !check;
  Fun.protect ~finally:(fun () -> recording := false) (fun () -> f x)

(** Applications, projections, case analyses and variables that may use a value. The values
    with the same uses share the same class: there are much fewer classes than values. *)
type users = { id : int; all : t list }

module S = Set.Make(Int)

(** The users of each node of the graph given by its edges: they are the same in a strongly
    connected component, which is found by the algorithm of Tarjan. *)
let users : (t * t) list -> t -> users = fun edges ->
  let next = Hashtbl.create 1001 in
  List.iter (fun (f,g) -> Hashtbl.add next f g) edges;
  let names = Hashtbl.create 1001 in
  let nb_users = ref 0 and nb_nodes = ref 0 and nb_sets = ref 0 in
  let new_set all =
    incr nb_sets;
    let id = !nb_sets in
    (all, lazy { id; all = List.map (Hashtbl.find names) (S.elements all) })
  in
  let empty = new_set S.empty in
  let own f = match f with
    | App _ | Prj _ | Cas _ | Var _ ->
       incr nb_users; Hashtbl.add names !nb_users f; new_set (S.singleton !nb_users)
    | _                             -> empty
  in
  (* we keep one of the sets if it contains the other one *)
  let union ((s,_) as p) ((t,_) as q) =
    if p == q || S.subset t s then p else if S.subset s t then q else new_set (S.union s t)
  in
  let ranks = Hashtbl.create 1001 and sets = Hashtbl.create 1001 in
  let stack = ref [] in
  (* gives the smallest rank found on the stack, and the users that are already known *)
  let rec visit f =
    incr nb_nodes;
    let rank = !nb_nodes in
    Hashtbl.add ranks f rank;
    stack := f :: !stack;
    let fn (low, s) g = match (Hashtbl.find_opt sets g, Hashtbl.find_opt ranks g) with
      | (Some t, _     ) -> (low, union s t)
      | (None  , Some r) -> (min low r, s)
      | (None  , None  ) -> let (r, t) = visit g in (min low r, union s t)
    in
    let (low, s) = List.fold_left fn (rank, own f) (Hashtbl.find_all next f) in
    if low = rank then pop f s;
    (low, s)
  and pop f s = match !stack with
    | []   -> assert false
    | g::l -> stack := l; Hashtbl.add sets g s; if g <> f then pop f s
  in
  fun f ->
    let (_, u) = match Hashtbl.find_opt sets f with
      | Some s -> s
      | None   -> snd (visit f)
    in
    Lazy.force u

(** Test that all the uses are in the graph between accessible nodes, that the
    values found inside others are sons of them, and forget all this. *)
let check_uses : (t -> users) -> (t -> bool) -> (t * string -> t list) -> unit =
  fun users live sons ->
  let missing (f,a) () l =
    if live f && live a && List.mem a (users f).all then l else (f,a) :: l
  in
  let bad = List.sort compare (Hashtbl.fold missing uses []) in
  List.iter (fun (f,a) -> wrn_msg "flow: %a used by %a" print f print a) bad;
  let missing (f,v) () l =
    let us = v :: (users v).all in
    if not (live (fst f)) || List.exists (fun s -> List.mem s us) (sons f) then l else (f,v) :: l
  in
  let bad' = List.sort compare (Hashtbl.fold missing found []) in
  let fn ((f,l),v) = wrn_msg "flow: %a found in %a (%s)" print v print f l in
  List.iter fn bad';
  let bad = List.map fst bad @ List.map snd bad' in
  if Hashtbl.length uses > 0 then
    wrn_msg "flow: %d uses, %d missing"
      (Hashtbl.length uses + Hashtbl.length found) (List.length bad);
  Hashtbl.reset uses; Hashtbl.reset found

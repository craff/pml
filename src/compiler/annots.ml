(** Annotations of the programmer on the code which is produced:
    - [#tail t], [#tailcons t]: this call is a jump, possibly under a constructor;
    - [val rec #loop f]: the same for all the calls of [f] in its own code;
    - [#erased] on an argument, a variable or a case analysis: it is not computed;
    - [#const t]: this value is computed by the compiler (ignored with [--constants 0]).

    They never change the program: it is refused if one of them is false. In the flow graph,
    there is an edge from the position of the term to the annotation. *)

open Extra

type t = { table : (Flow.loc, string) Hashtbl.t; mutable errors : (string * string) list }

let create : (Flow.t * Flow.t) list -> t = fun edges ->
  let table = Hashtbl.create 101 in
  let add e = match e with
    | (Flow.Ann l, Flow.Annot a) when not (List.mem a (Hashtbl.find_all table l)) ->
       Hashtbl.add table l a
    | _ -> () in
  List.iter add edges; { table; errors = [] }

let loc : Flow.t -> Flow.loc = fun k -> match Flow.source k with
  | Flow.(Lam l | App(l,_) | Rec l | Prj(l,_) | Con(l,_) | Cas l | Var(l,_) | Ann l) -> l
  | _                                                                                -> ("",0,0)

let has : t -> string -> Flow.t -> bool = fun t a k -> List.mem a (Hashtbl.find_all t.table (loc k))

(** The type of machine integers of the field [l] that is read at this node, if it is always the same: see
    [flow_number] in typing.ml. *)
let number : t -> string -> Flow.t -> Prim.kind option = fun t l k ->
  let l = l ^ "=" in
  let n = String.length l in
  let is a = String.length a > n && String.sub a 0 n = l in
  match List.filter is (Hashtbl.find_all t.table (loc k)) with
  | [a] -> List.assoc_opt (String.sub a n (String.length a - n)) Prim.kinds
  | _   -> None

(** Record an error at a position, given as a string: only the first one for each position. *)
let error : t -> string -> string -> unit = fun t pos msg ->
  if not (List.mem_assoc pos t.errors) then t.errors <- (pos,msg) :: t.errors

(** Stop if there are errors. *)
let finish : t -> unit = fun t ->
  let print (pos, msg) = Output.err_msg "%s: %s." pos msg in
  if t.errors <> [] then (List.iter print (List.sort compare t.errors); exit 1)

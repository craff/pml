(** The axioms that a value uses, in its definition or in the ones it contains. *)

open Ast
open Pos

module SSet = Set.Make(String)

(** Names of the definitions that contain [axiom]. *)
let axioms : value -> string list =
  let known = Hashtbl.create 101 in
  let rec fn v =
    (* two files may give the same name *)
    match List.assq_opt v (Hashtbl.find_all known v.value_name.elt) with
    | Some set -> set
    | None     ->
      let set = ref SSet.empty in
      let iterator : type a. Iter.recall -> a ex loc -> unit = fun {recall; default} e ->
        match e.elt with
        | Hint({elt = Axiom | Trust _; _}, _) -> set := SSet.add v.value_name.elt !set
        | VDef(d)                   -> set := SSet.union (fn d) !set
        | HDef(_,d)                 -> recall d.expr_def
        | _                         -> default e
      in
      Iter.(iter { defiterator with iterator; doclosed = true }) v.value_orig;
      Hashtbl.add known v.value_name.elt (v, !set); !set
  in
  fun v -> SSet.elements (fn v)

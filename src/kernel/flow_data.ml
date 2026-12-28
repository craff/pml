(** The data of the flow graph for each file: the edges of each definition and the
    constraints on abstract types. They are saved in the .pmi files. *)

open Sorts
open Ast
open Effect

(** {5 Constraints on abstract types}

    When typing for the flow graph only, a type may have to be included in an
    abstract type (the witness of a quantifier). This is a constraint on the
    quantified variable, that must hold for its instances. *)

(** A witness or an instance for the variable of a given quantifier. *)
type var = Var : Flow.loc * 'a sort * 'a ex Pos.loc -> var

(** The first component is one of the abstract types of the inclusion. *)
type cst = var * prop * prop

let csts : cst list ref = ref []
let insts : var list ref = ref []

(** Places where a part of the flow is unknown: the program can not be compiled. *)
let lost : Flow.loc list ref = ref []

let add_lost p = UTimed.(lost := p :: !lost)

let add_csts l = UTimed.(csts := l @ !csts)

let add_inst : type a. a sort -> (a, p) bndr -> a ex Pos.loc -> unit =
  fun s f u ->
    if is_type_sort s then
      UTimed.(insts := Var(Flow.loc (fst f), s, u) :: !insts)

(** {5 Flow of a file} *)

(** A definition is identified by its name and its position. *)
type def = string * Flow.loc

(** Edges of each definition. The edges that are needed by all of them have an
    empty name. *)
type edges = (def * (Flow.t * Flow.t) list) list

let defs : edges ref = ref []

(** To call after the typing of a definition. *)
let end_def : def -> unit = fun d ->
  Flow.end_effects ();
  if !Flow.edges <> [] then
    defs := (d, List.sort_uniq compare !Flow.edges) :: !defs;
  Flow.edges := []

type data =
  { edges : edges
  ; links : (Flow.loc * Flow.loc) list
  ; csts  : cst list
  ; insts : var list
  ; lost  : Flow.loc list }

(** The flow computed since the last call to [start]. *)
let current : unit -> data = fun () ->
  end_def ("", ("",0,0));
  { edges = !defs
  ; links = List.sort_uniq compare !Flow.links
  ; csts  = !csts
  ; insts = !insts
  ; lost  = List.sort_uniq compare !lost }

let set : data -> unit = fun d ->
  Flow.edges := []; defs := d.edges; Flow.links := d.links;
  csts := d.csts; insts := d.insts; lost := d.lost

(** The flow of the other files needed by the current one. *)
let files : (string * data) list ref = ref []

let loaded fn = List.mem_assoc fn !files
let load fn d = if not (loaded fn) then files := (fn, d) :: !files

(** To call when starting the compilation of a file. If the file is needed by
    another one ([not top]), the result must be given to [finish]. *)
let start : bool -> data = fun top ->
  if top then files := [];
  let d = current () in
  set { edges = []; links = []; csts = []; insts = []; lost = [] }; d

let finish : string -> data -> unit = fun fn d -> load fn (current ()); set d

(** Everything we know. *)
let all : (data -> 'a list) -> 'a list = fun f ->
  List.concat_map f (current () :: List.map snd !files)

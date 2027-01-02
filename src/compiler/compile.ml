(** Compilation to LLVM. Every value is a word. The flow graph gives the live code,
    the positions of the fields and the functions that an application may call. *)

open Extra
open Ast
open Ir
open Lower
open Link

(** Name of the executable, or of the LLVM file, when compiling. *)
let output : string option ref = ref None

(** True for the file given on the command line, when compiling. *)
let is_root () = !output <> None && match !Env.parents with
  | [_] -> true
  | _   -> false

(** Definitions of the root file, last first. *)
let roots : value list ref = ref []

(** Print the records that can be written in the block of an older one, and check it. *)
let temporal = ref false

let print_temporal info =
  let start = Sys.time () in
  let results = analyse ~all:true info in
  let open Temporal in
  let time = Sys.time () -. start in
  let print (c, r) =
    let msg = match r with
      | Nothing_to_reuse                      -> None
      | Reuse {old; changes}                  ->
         Some (Printf.sprintf "reuses %s, %d of %d fields change" old.name
                 (List.length changes) (List.length c.fields))
      | Refused (s, w)                        -> Some ("no: " ^ reason (s, w))
    in
    let name = Option.default "{}" c.con in
    Option.iter (Output.out "%s %s %s\n%!" (position_of c.node) name) msg
  in
  List.iter print results;
  match Simulate.run info (reuses results) with
  | s                               ->
     Output.out "records: %d built, %d in an old block, %d errors, analysis: %.3fs\n%!"
       s.built s.reused s.errors time
  | exception Simulate.C_function f ->
     Output.out "analysis: %.3fs, not tested because the program calls C: %s\n%!" time f

let compile : Flow_data.edges -> unit = fun edges ->
  match !output with
  | None    -> ()
  | Some fn ->
  let lost = Flow_data.(all (fun d -> d.lost)) in
  if lost <> [] then
    begin
      let fn (f,s,e) = Output.err_msg "The flow of the values is unknown at %s:%d-%d: \
                                       this program can not be compiled." f s e in
      List.iter fn lost; exit 1
    end;
  let terms = Hashtbl.create 101 in
  let def d =
    let id = Live.value_id d in
    try Hashtbl.find terms id with Not_found ->
      let t = Erase.term_erasure d.value_orig in
      Hashtbl.add terms id t; t
  in
  let root d = TValu(VVdef(d)) in
  let roots_t = List.rev_map root !roots in
  let annots = Annots.create (List.concat_map snd edges) in
  (* we only use the edges of accessible definitions *)
  let edges ids =
    let fn ((name,_) as id, _) = name = "" || Hashtbl.mem ids id in
    List.concat_map snd (List.filter fn edges)
  in
  let found = ref (Hashtbl.create 11) in
  let pure = Live.pure_calls (fun ids -> found := ids; edges ids) def roots_t in
  (* we begin with all the definitions that the program contains, and remove the ones that are not accessible: the other way
     needs as many steps as the calls are deep *)
  let rec fixpoint ids =
    let edges = edges ids in
    let users = Flow.users edges in
    let live = Live.compute pure users def roots_t in
    if Hashtbl.length live.defs < Hashtbl.length ids then fixpoint live.defs else (ids, users, live)
  in
  let (ids, users, live) = fixpoint !found in
  let links = Live.all_links users live in
  let layout = Layout.compute links in
  Layout.log layout;
  let tbl () = Hashtbl.create 1001 in
  let copies = tbl () in
  let track = ref None in
  let class_ = users in
  let users k =
    let all () =
      let us = List.filter (Hashtbl.mem live.nodes) (users (Flow.source k)).all in
      List.concat_map (fun u -> u :: Hashtbl.find_all copies u) us
    in
    match !track with
    | None                     -> all ()
    | Some Track.{ uses; funs } ->
       match Hashtbl.find_opt uses k with
       | Some l -> l
       | None   ->
          let possible u = match Hashtbl.find_opt funs u with
            | Some l -> List.mem k l
            | None   -> true
          in
          List.filter possible (all ())
  in
  let safe = tbl () in
  List.iter (fun (f,g) -> if g = Flow.No_callcc then Hashtbl.replace safe f ()) (edges ids);
  let info = { live; layout; single = single live links; users; class_ = (fun k -> (class_ (Flow.source k)).id); terms = def; globs = tbl (); defs = ref []
             ; file = ref ""; name = ref ""; deps = tbl ()
             ; lams = tbl (); apps = tbl (); cons = tbl (); updates = ref []; externs = ref []; not_built = ref []; youngs = ref []; values = tbl ()
             ; annots; erased = ref []; copy = ref 0; copies; here = ref (fun _ -> false); local = ref (fun _ -> false); partial = ref (fun _ -> true); higher = tbl ()
             ; no_callcc = (fun k -> Hashtbl.mem safe (Flow.source k)) } in
  (* the functions which are copied are only added when they are used *)
  List.iter (fun d -> if not (small info d) then ignore (glob info d)) (List.rev !roots);
  let t = Track.run info in
  track := Some t; info.here := t.here; info.local := t.local; info.partial := t.partial;
  if !temporal then print_temporal info else
  let to_file fn =
    let ch = open_out fn in
    print info ch; close_out ch
  in
  if Filename.check_suffix fn ".ll" then to_file fn
  else
    begin
      let tmp = Filename.temp_file "pml_" ".ll" in
      to_file tmp; link !(info.externs) tmp fn; Sys.remove tmp
    end

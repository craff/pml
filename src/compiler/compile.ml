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
  let s = Simulate.run info (reuses results) in
  Output.out "records: %d built, %d in an old block, %d errors, analysis: %.3fs\n%!"
    s.built s.reused s.errors time

let compare_updates = ref false

(* the two analyses of the updates given by the user *)
let print_rest info =
  let time f = let t = Sys.time () in let r = f () in (r, Sys.time () -. t) in
  let (old, t1) = time (fun () -> analyse ~all:false info) in
  let (res, t2) = time (fun () -> Rest.analyse info) in
  let place l = position_of (Flow.Ann l) in
  let print (u, r) =
    let node = match u.Rest.value with Con(_,_,Some (Rec(k,_))) | Con(k,_,_) | Rec(k,_) -> k | _ -> Flow.Non in
    let before = match List.find_opt (fun (c,_) -> c.Temporal.node = node) old with
      | Some (_, Temporal.Refused(s,w)) -> "no: " ^ reason (s,w)
      | Some _                          -> "yes"
      | None                            -> "?"
    in
    let now = match r with
      | Rest.Accepted       -> "yes"
      | Rest.Refused(s,p,q) -> Printf.sprintf "no: %s, %s then %s" s (place p) (place q)
    in
    Output.out "update %s\n  temporal %s\n  rest     %s\n%!" (position_of node) before now
  in
  List.iter print res;
  Output.out "temporal: %.3fs, rest: %.3fs\n%!" t1 t2

let compile : Flow_abs.edges -> unit = fun edges ->
  match !output with
  | None    -> ()
  | Some fn ->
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
  let pure = Live.pure_calls edges def roots_t in
  let rec fixpoint ids =
    let edges = edges ids in
    let users = Flow.users edges in
    let live = Live.compute pure users def roots_t in
    let news = List.filter (fun id -> not (Hashtbl.mem ids id))
                 (List.of_seq (Hashtbl.to_seq_keys live.defs)) in
    List.iter (fun id -> Hashtbl.add ids id ()) news;
    if news <> [] then fixpoint ids else (ids, users, live)
  in
  let (ids, users, live) = fixpoint (Hashtbl.create 11) in
  let links = Live.links users live in
  let layout = Layout.compute links in
  Layout.log layout;
  let tbl () = Hashtbl.create 1001 in
  let copies = tbl () in
  let track = ref None in
  let reached = users in
  let users k =
    let all () =
      let us = List.filter (Hashtbl.mem live.nodes) (users (Flow.source k)) in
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
  let info = { live; layout; single = single live links; reached; users; terms = def; globs = tbl (); defs = ref []
             ; file = ref ""; name = ref ""; deps = tbl ()
             ; lams = tbl (); apps = tbl (); cons = tbl (); updates = ref []; youngs = ref []; values = tbl ()
             ; annots; erased = ref []; copy = ref 0; copies; local = ref (fun _ -> false); partial = ref (fun _ -> true); higher = tbl ()
             ; no_callcc = (fun k -> Hashtbl.mem safe (Flow.source k)) } in
  (* the functions which are copied are only added when they are used *)
  List.iter (fun d -> if not (small info d) then ignore (glob info d)) (List.rev !roots);
  let t = Track.run info in
  track := Some t; info.local := t.local; info.partial := t.partial;
  if !compare_updates then print_rest info else
  if !temporal then print_temporal info else
  let to_file fn =
    let ch = open_out fn in
    print info ch; close_out ch
  in
  if Filename.check_suffix fn ".ll" then to_file fn
  else
    begin
      let tmp = Filename.temp_file "pml_" ".ll" in
      to_file tmp; link tmp fn; Sys.remove tmp
    end

(** Compilation of several files at the same time, with one process for each file. A file waits for
    the ones that it includes. *)

open Output

(* This variable tells a process to write its times in a file, that is added to the other ones. *)
let times = "PML_TIMES"

(* The files included by a file. Only the beginning of the lines is read. *)
let includes : string -> string list = fun fn ->
  let ch = open_in fn in
  let rec read acc =
    match input_line ch with
    | exception End_of_file -> close_in ch; List.rev acc
    | l ->
       match Scanf.sscanf l " include %[a-zA-Z0-9_.]" (fun s -> s) with
       | exception _ | "" -> read acc
       | s -> read (Env.find_module (String.split_on_char '.' s) :: acc)
  in
  read []

(* Print the output of a process, once it is finished. *)
let show : string -> unit = fun out ->
  let ch = open_in_bin out in
  print_string (really_input_string ch (in_channel_length ch));
  flush stdout; close_in ch; Sys.remove out

(** [compile jobs options files] compiles the files and all what they include. The [options] are the
    ones of the command line. It stops after the first error. *)
let compile : int -> string list -> string list -> unit = fun jobs options files ->
  let deps = Hashtbl.create 101 in
  let order = ref [] in
  let rec visit fn =
    if not (Hashtbl.mem deps fn) then
      begin
        let l = includes fn in
        Hashtbl.add deps fn l; List.iter visit l; order := fn :: !order
      end
  in
  List.iter visit files;
  let compiled = Hashtbl.create 101 in
  let running = Hashtbl.create 11 in
  let failed = ref false and interrupted = ref false in
  let start fn =
    let out = Filename.temp_file "pml" ".out" in
    let fd = Unix.(openfile out [O_WRONLY; O_TRUNC] 0o600) in
    let env = Array.append [| times ^ "=" ^ out ^ ".times" |] (Unix.environment ()) in
    let args = Array.of_list (Sys.executable_name :: options @ [fn]) in
    let pid = Unix.(create_process_env Sys.executable_name args env stdin fd fd) in
    Unix.close fd; Hashtbl.add running pid (fn, out)
  in
  let rec wait () = match Unix.wait () with
    (* Ctrl-C also stops the other processes: they print the position they have reached *)
    | exception Sys.Break when not !interrupted -> interrupted := true; failed := true; wait ()
    | (pid, status) ->
    let (fn, out) = Hashtbl.find running pid in
    Hashtbl.remove running pid; show out;
    let file = out ^ ".times" in
    if Sys.file_exists file then (Chrono.add file; Sys.remove file);
    if status = Unix.WEXITED 0 then Hashtbl.add compiled fn () else failed := true
  in
  let rec loop todo =
    let ready fn = List.for_all (Hashtbl.mem compiled) (Hashtbl.find deps fn) in
    let free = jobs - Hashtbl.length running in
    match List.find_opt ready todo with
    | Some fn when free > 0 && not !failed ->
       start fn; loop (List.filter ((<>) fn) todo)
    | _ when Hashtbl.length running > 0    -> wait (); loop todo
    | _ when !failed                       -> exit 1
    | _ when todo <> []                    ->
       err_msg "Files that include each other: %s." (String.concat ", " todo); exit 1
    | _                                    -> ()
  in
  loop (List.rev !order)

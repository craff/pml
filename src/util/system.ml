(** The system for which the program is compiled. *)

(** Another system, with the names of zig, such as [aarch64-macos]. *)
let target = ref ""

let host = lazy (
  if Sys.win32 then "x86_64-windows" else
    let ch = Unix.open_process_in "uname -sm" in
    let s = String.lowercase_ascii (input_line ch) in
    ignore (Unix.close_process_in ch); s)

exception Unknown of string

(** Other names of the same thing, given by [uname]. *)
let names =
  [ ("linux", ["linux"]) ; ("macos", ["macos"; "darwin"]) ; ("freebsd", ["freebsd"])
  ; ("windows", ["windows"]) ; ("x86_64", ["x86_64"; "amd64"]) ; ("aarch64", ["aarch64"; "arm64"]) ]

(** Is it the name of this system, or of this processor ? *)
let rec is name =
  if name = "unix" then not (is "windows") else
    match List.assoc_opt name names with
    | None    -> raise (Unknown name)
    | Some ns ->
       let words = String.split_on_char ' ' (String.map (fun c -> if c = '-' then ' ' else c)
                     (if !target = "" then Lazy.force host else !target)) in
       List.exists (fun n -> List.mem n words) ns

(** A test, as it is kept with the dependencies of a file. *)
let test name = Printf.sprintf "#%s=%b" name (is name)

(** Is this dependency a test, whose result has changed ? *)
let has_changed dep =
  dep.[0] = '#' && dep <> test (String.sub dep 1 (String.index dep '=' - 1))

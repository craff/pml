(** Directories that contain [lib/list.pml] for [include lib.list], after the current one: the ones of [PML_PATH], then
    the one of [make install], which is next to the program. *)
let path =
  let user = try String.split_on_char (if Sys.win32 then ';' else ':') (Sys.getenv "PML_PATH") with Not_found -> [] in
  let prefix = Filename.(dirname (dirname Sys.executable_name)) in
  List.filter ((<>) "") user @ [Filename.(concat (concat prefix "lib") "pml")]

// A dialog to choose a file, to read it or to write it. The names of a directory are read by [effects], in lib/app.pml.
include lib.bool
include lib.option
include lib.order
include lib.list
include lib.uint8
include lib.uint64
include lib.uint64_proofs
include lib.string
include lib.chars
include lib.error
include lib.file
include lib.directory
include lib.event
include lib.drawing
include lib.control
include lib.scroll
include lib.rows
include lib.field
include lib.dialog

// The names that end with "/" are directories. When [to_read], the names of the directory are not known yet.
type browser = { directory : str ; names : list⟨str⟩ ; chosen : uint64 ; file : str ; to_read : bool }
type browse = [ Line of uint64 ; File of str ; Names of list⟨str⟩ ; Accept ; Cancel ]
val new_browser : str ⇒ str ⇒ browser = fun directory file { { directory = directory, names = [], chosen = 18446744073709551615u64, file = file, to_read = true } }

//// Names ///////////////////////////////////////////////////////////////////

val last_char : str ⇒ char = fun s { let n = length s; if n =? 0u64 { 0u8 } else { at s (n - 1u64) } }
val is_directory_name : str ⇒ bool = fun s { last_char s =?₈ '/' }
val in_directory : str ⇒ str ⇒ str = fun d s { concat (d :: (if is_directory_name d { "" } else { "/" }) :: s :: []) }
val is_absolute : str ⇒ bool = fun s { if length s =? 0u64 { false } else { at s 0u64 =?₈ '/' } }
// The path of the file that is chosen: the name can be a path, which does not depend on the directory if it begins with "/".
val path_of : browser ⇒ str = fun b { if is_absolute b.file { b.file } else { in_directory b.directory b.file } }

// A path is a directory, which is empty or ends with "/", and the name of a file.
type path_parts = { directory : chars ; file : chars }
val rec split_path : chars ⇒ path_parts = fun l {
  case l { [] → { directory = [], file = [] } | c :: l →
    let p = split_path l;
    case p.directory { _ :: _ → { directory = c :: p.directory, file = p.file } | [] →
      if c =?₈ '/' { { directory = c :: [], file = p.file } } else { { directory = [], file = c :: p.file } } } } }
val rec split_path_law : ∀l∈chars, app (split_path l).directory (split_path l).file ≡ l = fun l {
  case l { [] → qed | c :: l → use split_path_law l; let p = split_path l;
    case p.directory { _ :: _ → qed | [] → if c =?₈ '/' { qed } else { qed } } } }
// The dialog begins with this file.
val browser_at : str ⇒ browser = fun path {
  let p = split_path (to_chars path); new_browser (case p.directory { [] → "." | _ :: _ → of_chars p.directory }) (of_chars p.file) }

val rec insert_name : str ⇒ list⟨str⟩ ⇒ list⟨str⟩ = fun s l {
  case l { [] → s :: [] | t :: m → case str_compare s t { Gr → t :: insert_name s m | Eq → s :: l | Ls → s :: l } } }
// The directories have "/" at the end, and "../" is the first name. A name is the one of a directory if its names can be read.
val rec marked_names : str ⇒ list⟨str⟩ ⇒ list⟨str⟩ ⇒ꜝ list⟨str⟩ = fun d l r {
  case l { [] → "../" :: r | s :: l →
    let is_directory : bool = try fail { let _ = names_in (in_directory d s) fail; true } with _ { false };
    marked_names d l (insert_name (if is_directory { concat (s :: "/" :: []) } else { s }) r) } }
val read_names : str ⇒ꜝ list⟨str⟩ = fun d {
  let l : list⟨str⟩ = try fail { names_in d fail } with _ { [] }; marked_names d l [] }

//// What each message does //////////////////////////////////////////////////

val rec nth_name : list⟨str⟩ ⇒ uint64 ⇒ str = fun l i { case l { [] → "" | s :: l → if i =? 0u64 { s } else { nth_name l (i - 1u64) } } }
val with_file_name : browser ⇒ uint64 ⇒ str ⇒ browser = fun b i s { { directory = b.directory, names = b.names, chosen = i, file = s, to_read = b.to_read } }
val browse_step : browse ⇒ browser ⇒ browser = fun m b {
  case m {
    Line[i]  →
      let s = nth_name b.names i;
      if is_directory_name s { { directory = in_directory b.directory s, names = [], chosen = 18446744073709551615u64, file = b.file, to_read = true } }
      else { with_file_name b i s }
    File[s]  → with_file_name b 18446744073709551615u64 s
    Names[l] → { directory = b.directory, names = l, chosen = b.chosen, file = b.file, to_read = false }
    Accept   → b
    Cancel   → b } }

//// The dialog //////////////////////////////////////////////////////////////

type two_held = both⟨held,held⟩
type browser_state = both⟨{},both⟨both⟨rail,listing⟩,both⟨writing,both⟨{},two_held⟩⟩⟩⟩
// [verb] is the name of the button, for example "Open" or "Write".
val file_dialog : ∀m, str ⇒ browser ⇒ (browse ⇒ m) ⇒ control⟨browser_state,m⟩ = fun verb b sent {
  let m such that sent : browse ⇒ m;
  let line : uint64 ⇒ m = fun i { sent Line[i] }; let file : str ⇒ m = fun s { sent File[s] };
  let answer : str ⇒ browse ⇒ control⟨held,m⟩ = fun s a { button s (sent a) };
  let names : control⟨both⟨rail,listing⟩,m⟩ = scrolled_rows 220u64 (list_box b.names b.chosen line);
  let answers : control⟨both⟨{},two_held⟩,m⟩ = beside space_beside (beside (answer verb Accept) (answer "Cancel" Cancel));
  let low : control⟨both⟨writing,both⟨{},two_held⟩⟩,m⟩ = above (field 320u64 b.file file) answers;
  on_keys (fun k { if is_enter k { sent Accept :: [] } else { if is_escape k { sent Cancel :: [] } else { [] } } })
    (margin 16u64 (above (label b.directory) (above names low))) }

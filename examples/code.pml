// A program in PML with its colors, and a border between two objects, which is moved with the mouse.
include lib.bool
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.string
include lib.string_print
include lib.chars
include lib.error
include lib.file
include lib.drawing
include lib.control
include lib.scroll
include lib.edit
include lib.field
include lib.editor
include lib.split
include lib.app

val colors : str ⇒ list⟨span⟩ =
  colors_of { comment = "//", keywords = "val" :: "rec" :: "fun" :: "case" :: "if" :: "else" :: "let" :: "type" :: "include" :: "qed" :: "use" :: "try" :: "with" :: [] }

//// The window //////////////////////////////////////////////////////////////

type action = [ Write of str ]
val act : action ⇒ str ⇒ str = fun a _ { case a { Write[s] → s } }
val write_action : str ⇒ action = fun s { Write[s] }
val first : str = "// The length of a list.\nval rec size : ∀a, list⟨a⟩ ⇒ nat = fun l {\n  case l {\n    []     → 0\n    _ :: l → 1 + size l } }\n"
val line_count : str ⇒ control⟨{},action⟩ = fun s { label (concat (decimal (line_number s (length s) + 1u64) :: " lines" :: [])) }
val program : app⟨str,action⟩ =
  { start = first, step = act, ending = when_closed, clock = no_clock, effects = no_effects
  , view = fun s { margin 8u64 (split_beside (editor 5u64 colors s write_action) (split_above (line_count s) (editor 2u64 (fun _ { [] }) s write_action))) } }
val main : {} =
  try fail { run_app program "Code" 560u64 260u64 fail } with e { print_str (error_name e); print "\n" }

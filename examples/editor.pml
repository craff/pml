// A polynomial a x + b: the fields and the document always correspond.
include lib.bool
include lib.option
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.string
include lib.string_print
include lib.chars
include lib.error
include lib.file
include lib.event
include lib.control
include lib.field
include lib.app

type texts = { a : str ; b : str }
type message = [ Set_a of str ; Set_b of str ; Clear ]
val step : message ⇒ texts ⇒ texts = fun m d {
  case m { Set_a[s] → { a = s, b = d.b } | Set_b[s] → { a = d.a, b = s } | Clear → { a = "", b = "" } } }
val set_a : str ⇒ message = fun s { Set_a[s] }
val set_b : str ⇒ message = fun s { Set_b[s] }
val clear : control⟨held,message⟩ = button "Clear" Clear
val program : app⟨texts,message⟩ =
  { start = { a = "3", b = "" }, step = step, finished = fun _ { false }, clock = no_clock, effects = no_effects
  , view = fun d {
      margin 12u64 (above (beside (label "a =") (field 20u64 d.a set_a))
        (above (beside (label "b =") (field 20u64 d.b set_b))
        (above (beside clear (beside space_beside (label (concat (d.a :: " x + " :: d.b :: []))))) space_above))) } }
val main : {} = try fail { run_app program "Editor" 400u64 160u64 fail } with e { print_str (error_name e); print "\n" }

// A list that is higher than its place, and a slider that also chooses one of its lines.
include lib.bool
include lib.nat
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
include lib.rows
include lib.app

type document = { chosen : uint64 ; last : uint64 ; lines : list⟨str⟩ }
type action = [ Choose of uint64 ]
val rec names : nat ⇒ uint64 ⇒ list⟨str⟩ = fun k n { case k { Zero → [] | S[k] → concat ("The line number " :: decimal n :: []) :: names k (n + 1u64) } }
val choose : uint64 ⇒ action = fun n { Choose[n] }
val act : action ⇒ document ⇒ document = fun a d { case a { Choose[n] → { chosen = n, last = d.last, lines = d.lines } } }
val lines_of : document ⇒ control⟨both⟨rail,listing⟩,action⟩ = fun d { scrolled_rows 120u64 (list_box d.lines d.chosen choose) }
val program : app⟨document,action⟩ =
  { start = { chosen = 2u64, last = 39u64, lines = names 40 0u64 }, step = act, ending = when_closed, clock = no_clock, effects = no_effects
  , view = fun d {
      margin 12u64 (above (lines_of d) (beside (slider d.last d.chosen choose) (label (concat ("Chosen: " :: decimal d.chosen :: []))))) } }
val main : {} =
  try fail { run_app program "Lists" 360u64 300u64 fail } with e { print_str (error_name e); print "\n" }

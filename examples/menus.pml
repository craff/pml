// A bar of menus, and three pages with tabs.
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
include lib.field
include lib.dialog
include lib.menu
include lib.app

type document = { page : uint64 ; number : uint64 ; text : str ; leaves : bool }
type action = [ Show of uint64 ; Change of uint64 ; Write of str ; Leave ]
val act : action ⇒ document ⇒ document = fun a d {
  case a {
    Show[n]   → { page = n, number = d.number, text = d.text, leaves = false } | Change[n] → { page = d.page, number = n, text = d.text, leaves = false }
    Write[s]  → { page = d.page, number = d.number, text = s, leaves = false } | Leave → { page = d.page, number = d.number, text = d.text, leaves = true } } }
val show_page : uint64 ⇒ action = fun n { Show[n] }
val change : uint64 ⇒ action = fun n { Change[n] }
val write_text : str ⇒ action = fun s { Write[s] }
val menus : list⟨menu⟨action⟩⟩ =
  { title = "File", lines = { text = "Clear the text", sent = Write[""] } :: { text = "Quit", sent = Leave } :: [] }
  :: { title = "Number", lines = { text = "Zero", sent = Change[0u64] } :: { text = "Fifty", sent = Change[50u64] } :: { text = "One hundred", sent = Change[100u64] } :: [] } :: []
type pages = both⟨gripped,both⟨writing,{}⟩⟩
val page_of : document ⇒ control⟨pages,action⟩ = fun d {
  either (d.page =? 0u64) (slider 100u64 d.number change)
    (either (d.page =? 1u64) (field 60u64 d.text write_text) (label (concat ("The number is " :: decimal d.number :: ", and the text is " :: d.text :: [])))) }
val program : app⟨document,action⟩ =
  { start = { page = 0u64, number = 30u64, text = "hello", leaves = false }, step = act, ending = { finished = fun d { d.leaves }, asked = fun _ { [] } }, clock = no_clock, effects = no_effects
  , view = fun d { with_menus menus (margin 12u64 (above (tab_bar ("Number" :: "Text" :: "Both" :: []) d.page show_page) (page_of d))) } }
val main : {} =
  try fail { run_app program "Menus" 380u64 200u64 fail } with e { print_str (error_name e); print "\n" }

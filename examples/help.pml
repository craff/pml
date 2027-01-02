// Some pages of help with links between them.
include lib.bool
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.string
include lib.string_print
include lib.error
include lib.file
include lib.drawing
include lib.control
include lib.scroll
include lib.rich
include lib.app

type page = [ Start ; Proofs ; Programs ]
type document = { page : page ; before : list⟨page⟩ }
type action = [ Go of page ; Back ]
val act : action ⇒ document ⇒ document = fun a d {
  case a { Go[p] → { page = p, before = d.page :: d.before } | Back → case d.before { [] → d | p :: l → { page = p, before = l } } } }
// The button always comes back to the page with the link.
val back_law : ∀p∈page, ∀d∈document, act Back (act Go[p] d) ≡ d = fun p d { qed }

val plain : str ⇒ span⟨action⟩ = fun s { { text = s, style = Plain } }
val bold : str ⇒ span⟨action⟩ = fun s { { text = s, style = Bold } }
val code : str ⇒ span⟨action⟩ = fun s { { text = s, style = Mono } }
val link : str ⇒ page ⇒ span⟨action⟩ = fun s p { { text = s, style = Link[Go[p]] } }
val page_text : page ⇒ list⟨block⟨action⟩⟩ = fun p {
  case p {
    Start →
      Title[plain "PML" :: []]
      :: Lines[plain "PML is a language where the programs and the " :: bold "proofs" :: plain " are written in the same way: a proof is a program, and it is checked by the same rules." :: []]
      :: Item[link "How to write a proof" Proofs :: plain ", with an example that is checked each time that this page is compiled." :: []]
      :: Item[link "How to compile a program" Programs :: plain ", on Linux, Windows or macOS." :: []] :: []
    Proofs →
      Title[plain "How to write a proof" :: []]
      :: Lines[plain "The word " :: code "qed" :: plain " asks the checker to find the end of a proof by itself. What it needs to know is given before, with " :: code "use" :: plain "." :: []]
      :: Lines[plain "The button of this page is proved: after a " :: bold "link" :: plain ", it comes back to the page where the link was. See also " :: link "the programs" Programs :: plain "." :: []] :: []
    Programs →
      Title[plain "How to compile a program" :: []]
      :: Lines[code "pml -c program.pml -o program" :: []]
      :: Lines[plain "The option " :: code "--target" :: plain " gives a program for another system. The " :: link "proofs" Proofs :: plain " are not in the program: they cost nothing." :: []] :: [] } }

val program : app⟨document,action⟩ =
  { start = { page = Start, before = [] }, step = act, ending = when_closed, clock = no_clock, effects = no_effects
  , view = fun d { margin 14u64 (above (scrollable 160u64 (rich_text 420u64 (page_text d.page))) (beside (button "Back" Back) space_beside)) } }
val main : {} =
  try fail { run_app program "Help" 460u64 300u64 fail } with e { print_str (error_name e); print "\n" }

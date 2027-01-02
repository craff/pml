// A small editor of one line: the file is chosen in a dialog, read and written. The window asks a question before it is closed if the text is
// not in a file.
include lib.bool
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.string
include lib.string_print
include lib.chars
include lib.error
include lib.file
include lib.event
include lib.drawing
include lib.control
include lib.field
include lib.scroll
include lib.dialog
include lib.file_dialog
include lib.app

// What is being asked to the user, or to the system.
type work = [ Nothing ; Choose_read ; Choose_write ; Reading of str ; Writing of str ; Leaving ; Gone ]
type document = { text : str ; saved : bool ; browser : browser ; work : work ; report : str }
type action = [ Write of str ; Open ; Save ; Browse of browse ; Was_read of str ; Was_written ; Failed ; Leave ; Stay ; Quit ]

val with_work : document ⇒ work ⇒ document = fun d w { { text = d.text, saved = d.saved, browser = d.browser, work = w, report = d.report } }
val act : action ⇒ document ⇒ document = fun a d {
  case a {
    Write[s]    → { text = s, saved = false, browser = d.browser, work = d.work, report = d.report }
    Open        → { text = d.text, saved = d.saved, browser = new_browser d.browser.directory d.browser.file, work = Choose_read, report = "" }
    Save        → { text = d.text, saved = d.saved, browser = new_browser d.browser.directory d.browser.file, work = Choose_write, report = "" }
    Was_read[s] → { text = s, saved = true, browser = d.browser, work = Nothing, report = "The file is read." }
    Was_written → { text = d.text, saved = true, browser = d.browser, work = Nothing, report = "The file is written." }
    Failed      → { text = d.text, saved = d.saved, browser = d.browser, work = Nothing, report = "The system refuses this file." }
    Leave       → with_work d Leaving
    Stay        → with_work d Nothing
    Quit        → with_work d Gone
    Browse[m]   →
      case m {
        Cancel → with_work d Nothing
        Accept → case d.work { Choose_read → with_work d Reading[path_of d.browser] | Choose_write → with_work d Writing[path_of d.browser] | _ → d }
        _      → { text = d.text, saved = d.saved, browser = browse_step m d.browser, work = d.work, report = d.report } } } }
val is_choosing : document ⇒ bool = fun d { case d.work { Choose_read → true | Choose_write → true | _ → false } }
// The text is only said to be in a file after the system has written it, or read it.
val saved_law : ∀a∈action, ∀d∈document, d.saved ≡ false ⇒ (act a d).saved ≡ true ⇒ [ Read of (∃s, a∈(action | a ≡ Was_read[s])) ; Written of a ≡ Was_written ] =
  fun a d _ _ {
    case a {
      Was_read[s] → Read[a] | Was_written → Written[qed] | Write[_] → qed | Open → qed | Save → qed | Failed → qed | Leave → qed | Stay → qed | Quit → qed
      Browse[m] → case m { Cancel → qed | Accept → let p = path_of d.browser; case d.work { Nothing → qed | Choose_read → qed | Choose_write → qed | Reading[_] → qed | Writing[_] → qed | Leaving → qed | Gone → qed }
        Line[_] → let b = browse_step m d.browser; qed | File[_] → let b = browse_step m d.browser; qed | Names[_] → let b = browse_step m d.browser; qed } } }

// Closing the window asks a question if and only if a text would be lost.
val is_lost : document ⇒ bool = fun d { not (d.saved || length d.text =? 0u64) }
val close_actions : document ⇒ list⟨action⟩ = fun d { if is_lost d { Leave :: [] } else { [] } }
val is_gone : document ⇒ bool = fun d { case d.work { Gone → true | _ → false } }
// The program never ends by itself: only the answer does it.
val gone_law : ∀a∈action, ∀d∈document, is_gone d ≡ false ⇒ is_gone (act a d) ≡ true ⇒ a ≡ Quit = fun a d _ _ {
  case a {
    Quit → qed | Was_read[s] → qed | Was_written → qed | Write[_] → qed | Open → qed | Save → qed | Failed → qed | Leave → qed | Stay → qed
    Browse[m] → case m { Cancel → qed | Accept → let p = path_of d.browser; case d.work { Nothing → qed | Choose_read → qed | Choose_write → qed | Reading[_] → qed | Writing[_] → qed | Leaving → qed | Gone → qed }
      Line[_] → let b = browse_step m d.browser; qed | File[_] → let b = browse_step m d.browser; qed | Names[_] → let b = browse_step m d.browser; qed } } }

val perform : document ⇒ꜝ list⟨action⟩ = fun d {
  case d.work {
    Reading[p] → try fail { let s = read_file p fail; Was_read[s] :: [] } with _ { Failed :: [] }
    Writing[p] → try fail { write_file p d.text fail; Was_written :: [] } with _ { Failed :: [] }
    _ → if is_choosing d && d.browser.to_read { Browse[Names[read_names d.browser.directory]] :: [] } else { [] } } }
val is_wanted : document ⇒ bool = fun d {
  case d.work { Reading[_] → true | Writing[_] → true | Nothing → false | Leaving → false | Gone → false | Choose_read → d.browser.to_read | Choose_write → d.browser.to_read } }

val write_action : str ⇒ action = fun s { Write[s] }
val browse_action : browse ⇒ action = fun m { Browse[m] }
val open_button : control⟨held,action⟩ = button "Open" Open
val save_button : control⟨held,action⟩ = button "Write" Save
type bar_state = both⟨held,both⟨held,{}⟩⟩
val bar : document ⇒ control⟨bar_state,action⟩ = fun d {
  beside open_button (beside save_button (label (if d.saved { d.report } else { concat ("Not in a file. " :: d.report :: []) }))) }
type window_state = both⟨both⟨both⟨writing,both⟨{},bar_state⟩⟩,browser_state⟩,asked⟩
val is_leaving : document ⇒ bool = fun d { case d.work { Leaving → true | _ → false } }
val close leave_question : control⟨asked,action⟩ = question "The text is not in a file. Do you want to quit?" { yes = "Quit", on_yes = Quit, no = "Stay", on_no = Stay }
val window_of : document ⇒ control⟨window_state,action⟩ = fun d {
  with_dialog (is_leaving d) leave_question (with_dialog (is_choosing d) (file_dialog (case d.work { Choose_read → "Open" | _ → "Write" }) d.browser browse_action)
    (margin 12u64 (above (field 400u64 d.text write_action) (above space_above (bar d))))) }
val program : app⟨document,action⟩ =
  { start = { text = "", saved = false, browser = new_browser "." "text.txt", work = Nothing, report = "" }, step = act, ending = { finished = is_gone, asked = close_actions }, clock = no_clock
  , effects = { wanted = is_wanted, perform = perform }, view = window_of }
val main : {} =
  try fail { run_app program "Files" 520u64 420u64 fail } with e { print_str (error_name e); print "\n" }

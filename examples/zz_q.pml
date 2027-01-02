// The scene of examples/space.pml in a window: the mouse turns it, and the user chooses the quality for the speed of the machine.
include lib.bool
include lib.option
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.int64
include lib.float32
include lib.float64
include lib.string
include lib.string_print
include lib.error
include lib.file
include lib.event
include lib.drawing
include lib.scene
include lib.control
include lib.dialog
include lib.app
include lib.space
include lib.solids
include examples.space

// [coarse] asks for a larger grain while the mouse moves, if the processor draws the picture.
type view = { turn : float64 ; tilt : float64 ; quality : quality ; coarse : bool ; moving : bool }
type change = [ Shadows ; Mirrors ; Coarse ; Turn of { x : uint64 ; y : uint64 } ; Stop ]
val angle : uint64 ⇒ float64 = fun n { f64_of_i64 (i64_of_u64 n) *ᶠ 0.01f64 }
val between64 : float64 ⇒ float64 ⇒ float64 ⇒ float64 = fun a b x { if x <ᶠ a { a } else { if b <ᶠ x { b } else { x } } }
val change_view : change ⇒ view ⇒ view = fun a v {
  let q = v.quality;
  case a {
    Shadows → { v with quality = { shadows = not q.shadows, mirrors = q.mirrors } }
    Mirrors → { v with quality = { shadows = q.shadows, mirrors = if q.mirrors =? 0u64 { 2u64 } else { 0u64 } } }
    Coarse  → { v with coarse = not v.coarse }
    Turn[p] → { turn = v.turn -ᶠ angle p.x, tilt = between64 0.05f64 1.5f64 (v.tilt +ᶠ angle p.y), quality = q, coarse = v.coarse, moving = true }
    Stop    → { v with moving = false } } }

// [asked] says if the user has to confirm the end of the program.
type document = { view : view ; asked : bool ; finished : bool }
type action = [ Change of change ; Ask ; Stay ; Quit ]
val act : action ⇒ document ⇒ document = fun a d {
  case a {
    Change[c] → { view = change_view c d.view, asked = d.asked, finished = d.finished }
    Ask       → { view = d.view, asked = true, finished = d.finished }
    Stay      → { view = d.view, asked = false, finished = d.finished }
    Quit      → { view = d.view, asked = d.asked, finished = true } } }
// Only the answer to the question ends the program.
val quit_law : ∀a∈action, ∀d∈document, d.finished ≡ false ⇒ (act a d).finished ≡ true ⇒ a ≡ Quit = fun a d _ _ {
  case a { Change[c] → let v = change_view c d.view; qed | Ask → qed | Stay → qed | Quit → qed } }

val shadows_box : view ⇒ control⟨held,action⟩ = fun v { check_box "Shadows" v.quality.shadows Change[Shadows] }
val mirrors_box : view ⇒ control⟨held,action⟩ = fun v { check_box "Mirrors" (not (v.quality.mirrors =? 0u64)) Change[Mirrors] }
val coarse_box : view ⇒ control⟨held,action⟩ = fun v { check_box "Coarse while it moves" v.coarse Change[Coarse] }
val quit_button : control⟨held,action⟩ = button "Quit" Ask
val close quit_question : control⟨asked,action⟩ = question "Do you want to quit?" { yes = "Quit", on_yes = Quit, no = "Stay", on_no = Stay }

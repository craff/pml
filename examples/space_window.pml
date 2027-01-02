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
include lib.vector32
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
// A click on the box changes the shadows, and only them.
val shadows_law : ∀h∈theme, ∀b∈box, ∀p∈mouse, ∀s∈held, ∀d∈document, p.button ≡ 1u64 ⇒ s.held ≡ true ⇒ is_in b p.place ≡ true ⇒
  (fold_left (fun d m { act m d }) d ((shadows_box d.view).react h b Release[p] s).messages).view
    ≡ { d.view with quality = { shadows = not d.view.quality.shadows, mirrors = d.view.quality.mirrors } } = fun h b p s d _ _ _ {
  if d.view.quality.shadows { qed } else { qed } }

val first_view : view = { turn = 0.2f64, tilt = 0.35f64, quality = { shadows = true, mirrors = 2u64 }, coarse = false, moving = false }
val program : app⟨document,action⟩ =
  { start = { view = first_view, asked = false, finished = false }, step = act, ending = { finished = fun d { d.finished }, asked = fun _ { [] } }, clock = no_clock, effects = no_effects
  , view = fun d {
      let v = d.view;
      let scene : uint64 ⇒ uint64 ⇒ scene⟨action⟩ = fun w h {
        let ratio = if h =? 0u64 { 1f32 } else { f32_of_u64 w /ᶠ₃₂ f32_of_u64 h };
        space_scene v.quality (turn_around (xyz 0f32 0.6f32 0f32) 5.5f32 v.turn v.tilt 0.45f32 ratio) };
      let grain : pos64 = if v.coarse && v.moving { 4u64 } else { 1u64 };
      let c = margin 12u64 (above (draggable (fun x y { Change[Turn[{ x = x, y = y }]] }) Change[Stop] (canvas_for { grain = grain, smooth = false } 240u64 180u64 scene))
        (beside (shadows_box v) (beside (mirrors_box v) (beside (coarse_box v) (beside space_beside quit_button)))));
      with_dialog d.asked quit_question (on_keys (fun k { if is_escape k { Ask :: [] } else { [] } }) c) } }
val main : {} =
  try fail { run_app program "Space" 640u64 480u64 fail } with e { print_str (error_name e); print "\n" }

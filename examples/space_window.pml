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
include lib.app
include lib.space
include lib.solids
include examples.space

// [grain] is larger while the mouse moves, if the picture is too slow.
type document = { turn : float64 ; tilt : float64 ; quality : quality ; coarse : bool ; moving : bool }
type action = [ Shadows ; Mirrors ; Coarse ; Turn of { x : uint64 ; y : uint64 } ; Stop ]
val angle : uint64 ⇒ float64 = fun n { f64_of_i64 (i64_of_u64 n) *ᶠ 0.01f64 }
val between64 : float64 ⇒ float64 ⇒ float64 ⇒ float64 = fun a b x { if x <ᶠ a { a } else { if b <ᶠ x { b } else { x } } }
val act : action ⇒ document ⇒ document = fun a d {
  let q = d.quality;
  case a {
    Shadows → { d with quality = { shadows = not q.shadows, mirrors = q.mirrors } }
    Mirrors → { d with quality = { shadows = q.shadows, mirrors = if q.mirrors =? 0u64 { 2u64 } else { 0u64 } } }
    Coarse  → { d with coarse = not d.coarse }
    Turn[p] → { turn = d.turn -ᶠ angle p.x, tilt = between64 0.05f64 1.5f64 (d.tilt +ᶠ angle p.y), quality = q, coarse = d.coarse, moving = true }
    Stop    → { d with moving = false } } }

val shadows_box : document ⇒ control⟨held,action⟩ = fun d { check_box "Shadows" d.quality.shadows Shadows }
val mirrors_box : document ⇒ control⟨held,action⟩ = fun d { check_box "Mirrors" (not (d.quality.mirrors =? 0u64)) Mirrors }
val coarse_box : document ⇒ control⟨held,action⟩ = fun d { check_box "Coarse while it moves" d.coarse Coarse }
// A click on the box changes the shadows, and only them.
val shadows_law : ∀h∈theme, ∀b∈box, ∀p∈mouse, ∀s∈held, ∀d∈document, p.button ≡ 1u64 ⇒ s.held ≡ true ⇒ is_in b p.place ≡ true ⇒
  fold_left (fun d m { act m d }) d ((shadows_box d).react h b Release[p] s).messages
    ≡ { d with quality = { shadows = not d.quality.shadows, mirrors = d.quality.mirrors } } = fun h b p s d _ _ _ {
  if d.quality.shadows { qed } else { qed } }

val program : app⟨document,action⟩ =
  { start = { turn = 0.2f64, tilt = 0.35f64, quality = { shadows = true, mirrors = 2u64 }, coarse = false, moving = false }, step = act
  , view = fun d {
      let scene : uint64 ⇒ uint64 ⇒ scene⟨action⟩ = fun w h {
        let ratio = if h =? 0u64 { 1f32 } else { f32_of_u64 w /ᶠ₃₂ f32_of_u64 h };
        space_scene d.quality (turn_around (xyz 0f32 0.6f32 0f32) 5.5f32 d.turn d.tilt 0.45f32 ratio) };
      let grain : pos64 = if d.coarse && d.moving { 4u64 } else { 1u64 };
      margin 12u64 (above (draggable (fun x y { Turn[{ x = x, y = y }] }) Stop (canvas_for grain 240u64 180u64 scene))
        (beside (shadows_box d) (beside (mirrors_box d) (beside (coarse_box d) space_beside)))) } }
val main : {} =
  try fail { run_app program "Space" 640u64 480u64 fail } with e { print_str (error_name e); print "\n" }

// The scene of examples/space.pml, turned with a ball. The scene can also be turned itself, as if it was in a ball.
include lib.bool
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.float32
include lib.string
include lib.string_print
include lib.error
include lib.file
include lib.drawing
include lib.scene
include lib.control
include lib.vector32
include lib.space
include lib.solids
include lib.trackball
include lib.app
include examples.space

// [moving] says if the mouse is turning the ball: the picture is then computed faster, if the processor draws it.
type document = { frame : frame ; moving : bool }
type action = [ Turn of rotation ; Stop ; Front ]
val from_above : frame = turned (rotation_between (xyz 0f32 0f32 1f32) (unit32 (xyz 0.1f32 -0.18f32 1f32))) first_frame
val act : action ⇒ document ⇒ document = fun a d {
  case a { Turn[r] → { frame = turned r d.frame, moving = true } | Stop → { frame = d.frame, moving = false } | Front → { frame = from_above, moving = false } } }
val turn : rotation ⇒ action = fun r { Turn[r] }

val program : app⟨document,action⟩ =
  { start = { frame = from_above, moving = false }, step = act, ending = when_closed, clock = no_clock, effects = no_effects
  , view = fun d {
      let scene : uint64 ⇒ uint64 ⇒ scene⟨action⟩ = fun w h {
        let ratio = if h =? 0u64 { 1f32 } else { f32_of_u64 w /ᶠ₃₂ f32_of_u64 h };
        space_scene { shadows = true, mirrors = 1u64 } (camera_of d.frame (xyz 0f32 0.6f32 0f32) 5.5f32 0.45f32 ratio) };
      let grain : pos64 = if d.moving { 4u64 } else { 1u64 };
      margin 10u64 (beside (above (ball 110u64 d.frame turn Stop) (above (button "Front" Front) space_above))
        (trackball turn Stop (canvas_for { grain = grain, smooth = false } 240u64 180u64 scene))) } }
val main : {} =
  try fail { run_app program "Trackball" 560u64 320u64 fail } with e { print_str (error_name e); print "\n" }

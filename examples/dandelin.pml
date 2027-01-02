// The spheres of Dandelin: the point P goes around the section of a cone by a plane. The segments with the same color have the same length, because
// they are tangent to the same sphere, and PT1 + PT2 does not change. The proof is in examples/dandelin_proof.pml.
include lib.bool
include lib.option
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.int64
include lib.float32
include lib.float64
include lib.functions
include lib.string
include lib.string_print
include lib.chars
include lib.error
include lib.file
include lib.event
include lib.wire
include lib.drawing
include lib.scene
include lib.control
include lib.scroll
include lib.app
include lib.vector32
include lib.space
include lib.solids
include examples.space

//// The figure //////////////////////////////////////////////////////////////

// The sine and the cosine of the angle of the cone, and of the one of the plane.
val sine : float32 = 0.4472136f32
val cosine : float32 = 0.8944272f32
val plane_sine : float32 = 0.4226183f32
val plane_cosine : float32 = 0.9063078f32
val top : vector32 = xyz 0f32 3.9f32 0f32
val down : float32 ⇒ vector32 = fun d { xyz 0f32 (top.y -ᶠ₃₂ d) 0f32 }
// The plane is at this distance from the top.
val plane_distance : float32 = 1.45f32
val plane_normal : vector32 = xyz plane_sine (0f32 -ᶠ₃₂ plane_cosine) 0f32
// The centers are on the axis, at the distances where the sphere is tangent to the cone and to the plane.
val depth1 : float32 = plane_distance /ᶠ₃₂ (plane_cosine +ᶠ₃₂ sine)
val depth2 : float32 = plane_distance /ᶠ₃₂ (plane_cosine -ᶠ₃₂ sine)
val focus1 : vector32 = along32 (down depth1) (depth1 *ᶠ₃₂ sine) plane_normal
val focus2 : vector32 = along32 (down depth2) (0f32 -ᶠ₃₂ depth2 *ᶠ₃₂ sine) plane_normal

type figure = { p : vector32 ; t1 : vector32 ; t2 : vector32 }
val figure_at : float64 ⇒ figure = fun time {
  let u = f32_of_f64 (cos time); let v = f32_of_f64 (sin time); let g = xyz (sine *ᶠ₃₂ u) (0f32 -ᶠ₃₂ cosine) (sine *ᶠ₃₂ v);
  let r = plane_distance /ᶠ₃₂ (plane_sine *ᶠ₃₂ sine *ᶠ₃₂ u +ᶠ₃₂ plane_cosine *ᶠ₃₂ cosine);
  { p = along32 top r g, t1 = along32 top (depth1 *ᶠ₃₂ cosine) g, t2 = along32 top (depth2 *ᶠ₃₂ cosine) g } }
val distance32 : vector32 ⇒ vector32 ⇒ float32 = fun p q { let u = along32 q -1f32 p; f32_sqrt (dot32 u u) }

// The part of the surface [s] between two planes near the height y.
val circle_of : quadric32 ⇒ float32 ⇒ material32 ⇒ solid⟨float32⟩ = fun s y m {
  solid_of s (plane (xyz 0f32 (y +ᶠ₃₂ 0.02f32) 0f32) (xyz 0f32 1f32 0f32) :: plane (xyz 0f32 (y -ᶠ₃₂ 0.02f32) 0f32) (xyz 0f32 -1f32 0f32) :: []) m }
val dandelin_space : camera⟨float32⟩ ⇒ figure ⇒ space⟨float32⟩ = fun camera f {
  let grey = colored 0.5f32 0.5f32 0.56f32; let yellow = colored 1f32 0.75f32 0.1f32; let blue = colored 0.1f32 0.6f32 1f32; let red = colored 0.95f32 0.15f32 0.15f32;
  let axis = xyz 0f32 1f32 0f32; let whole = cone top axis 0.5f32; let inner = cone top axis 0.48f32;
  // only the half of the cone and of the plane that is behind is drawn
  let behind = plane top (xyz camera.eye.x 0f32 camera.eye.z); let cut = plane (down (plane_distance /ᶠ₃₂ plane_cosine)) plane_normal;
  let ball = fun p r m { solid_of (sphere p r) [] m }; let bar : vector32 ⇒ material32 ⇒ solid⟨float32⟩ = fun q m {
    let u = unit32 (along32 q -1f32 f.p); solid_of (cylinder f.p u 0.035f32) (plane f.p (scale32 -1f32 u) :: plane q u :: []) m };
  { camera = camera, light = along32 camera.eye 3f32 (xyz 0f32 1f32 0f32)
  , solids = solid_of whole (behind :: plane (xyz 0f32 0f32 0f32) (xyz 0f32 -1f32 0f32) :: plane top axis :: []) grey
      :: solid_of cut (behind :: opposite whole :: sphere (down 1.6f32) 1.7f32 :: []) (colored 0.35f32 0.6f32 0.4f32)
      :: solid_of cut (whole :: opposite inner :: plane top axis :: []) red
      :: ball (down depth1) (depth1 *ᶠ₃₂ sine *ᶠ₃₂ 0.995f32) (colored 0.95f32 0.9f32 0.72f32)
      :: ball (down depth2) (depth2 *ᶠ₃₂ sine *ᶠ₃₂ 0.995f32) (colored 0.72f32 0.86f32 0.95f32)
      :: circle_of (sphere (down depth1) (depth1 *ᶠ₃₂ sine *ᶠ₃₂ 1.005f32)) f.t1.y yellow
      :: circle_of (sphere (down depth2) (depth2 *ᶠ₃₂ sine *ᶠ₃₂ 1.005f32)) f.t2.y blue
      :: bar focus1 yellow :: bar f.t1 yellow :: bar focus2 blue :: bar f.t2 blue
      :: ball f.p 0.07f32 red :: ball focus1 0.06f32 yellow :: ball focus2 0.06f32 blue :: ball f.t1 0.06f32 yellow :: ball f.t2 0.06f32 blue :: [] } }

//// The window //////////////////////////////////////////////////////////////

type view = { turn : float64 ; tilt : float64 ; quality : quality }
// The time goes from 0 to 2π, and starts again.
type document = { time : float64 ; speed : float64 ; paused : bool ; view : view }
type action = [ Tick of uint64 ; Go of uint64 ; Pause ; Restart ; Slower ; Faster ; Shadows ; Mirrors ; Turn of { x : uint64 ; y : uint64 } ; Stop ]
val radians : uint64 ⇒ float64 = fun n { f64_of_i64 (i64_of_u64 n) *ᶠ 0.01f64 }
val between64 : float64 ⇒ float64 ⇒ float64 ⇒ float64 = fun a b x { if x <ᶠ a { a } else { if b <ᶠ x { b } else { x } } }
val new_view : document ⇒ view ⇒ document = fun d v { { time = d.time, speed = d.speed, paused = d.paused, view = v } }
val new_speed : document ⇒ float64 ⇒ document = fun d k { { time = d.time, speed = between64 0.1f64 10f64 (d.speed *ᶠ k), paused = d.paused, view = d.view } }
val in_turn : float64 ⇒ float64 = fun x { if x <ᶠ 6.283185307179586f64 { x } else { x -ᶠ 6.283185307179586f64 } }
val act : action ⇒ document ⇒ document = fun a d {
  let v = d.view; let q = v.quality;
  case a {
    Tick[n] → { time = in_turn (d.time +ᶠ d.speed *ᶠ f64_of_u64 n *ᶠ 0.001f64), speed = d.speed, paused = d.paused, view = v }
    Go[n]   → { time = f64_of_u64 n *ᶠ 0.01f64, speed = d.speed, paused = d.paused, view = v }
    Pause   → { time = d.time, speed = d.speed, paused = not d.paused, view = v }
    Restart → { time = 0f64, speed = d.speed, paused = d.paused, view = v }
    Slower  → new_speed d 0.7f64
    Faster  → new_speed d 1.4f64
    Shadows → new_view d { turn = v.turn, tilt = v.tilt, quality = { shadows = not q.shadows, mirrors = q.mirrors } }
    Mirrors → new_view d { turn = v.turn, tilt = v.tilt, quality = { shadows = q.shadows, mirrors = if q.mirrors =? 0u64 { 1u64 } else { 0u64 } } }
    Turn[p] → new_view d { turn = v.turn -ᶠ radians p.x, tilt = between64 -0.3f64 1.4f64 (v.tilt +ᶠ radians p.y), quality = q }
    Stop    → d } }

// A length with three figures after the point.
val three : float32 ⇒ str = fun x {
  let n = f32_to_u64 (x *ᶠ₃₂ 1000f32 +ᶠ₃₂ 0.5f32); let r = decimal (1000u64 + n % 1000u64);
  concat (decimal (n / 1000u64) :: "." :: slice r 1u64 3u64 :: []) }
val lengths : document ⇒ str = fun d {
  let f = figure_at d.time; let a = distance32 f.p focus1; let b = distance32 f.p focus2;
  concat ("PF1 = PT1 = " :: three a :: "     PF2 = PT2 = " :: three b :: "     PF1 + PF2 = " :: three (a +ᶠ₃₂ b)
    :: "     T1T2 = " :: three (distance32 f.t1 f.t2) :: []) }
val pause_button : document ⇒ control⟨held,action⟩ = fun d { button (if d.paused { "Play" } else { "Pause" }) Pause }
val restart_button : control⟨held,action⟩ = button "Start again" Restart
val slower_button : control⟨held,action⟩ = button "Slower" Slower
val faster_button : control⟨held,action⟩ = button "Faster" Faster
val time_slider : document ⇒ control⟨gripped,action⟩ = fun d { slider 628u64 (f64_to_u64 (d.time *ᶠ 100f64)) (fun n { Go[n] }) }
val shadows_box : document ⇒ control⟨held,action⟩ = fun d { check_box "Shadows" d.view.quality.shadows Shadows }
val mirrors_box : document ⇒ control⟨held,action⟩ = fun d { check_box "Mirrors" (not (d.view.quality.mirrors =? 0u64)) Mirrors }
val program : app⟨document,action⟩ =
  { start = { time = 0f64, speed = 1f64, paused = false, view = { turn = -0.5f64, tilt = 0.3f64, quality = { shadows = false, mirrors = 0u64 } } }
  , step = act, ending = when_closed, clock = { running = fun d { not d.paused }, tick = fun n { Tick[n] :: [] } }, effects = no_effects
  , view = fun d {
      let v = d.view;
      let scene : uint64 ⇒ uint64 ⇒ scene⟨action⟩ = fun w h {
        let ratio = if h =? 0u64 { 1f32 } else { f32_of_u64 w /ᶠ₃₂ f32_of_u64 h };
        let camera = turn_around (xyz 0f32 1.75f32 0f32) 8f32 v.turn v.tilt 0.3f32 ratio;
        case space_object v.quality (dandelin_space camera (figure_at d.time)) None { None → [] | Some[o] → o :: [] } };
      margin 12u64 (above (draggable (fun x y { Turn[{ x = x, y = y }] }) Stop (canvas_for { grain = 4u64, smooth = true } 300u64 300u64 scene)) (above (label (lengths d))
        (beside (pause_button d) (beside restart_button (beside slower_button (beside faster_button
          (beside (time_slider d) (beside (shadows_box d) (mirrors_box d))))))))) } }
val main : {} =
  try fail { run_app program "Dandelin" 720u64 640u64 fail } with e { print_str (error_name e); print "\n" }

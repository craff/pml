// A ball in front of a picture, that the mouse turns with what is in the picture.
include lib.bool
include lib.uint64
include lib.int64
include lib.float32
include lib.event
include lib.drawing
include lib.control
include lib.vector32

// A unit quaternion: the sine of half of the angle times the axis, and the cosine. The axes are right, up and to the eye.
type rotation = { axis : vector32 ; cosine : float32 }

// The signed distance from the middle, in half sizes.
val from_middle : uint64 ⇒ uint64 ⇒ uint64 ⇒ uint64 ⇒ float32 = fun x from size all {
  let d = f32_of_i64 (i64_of_u64 (x - from)) -ᶠ₃₂ 0.5f32 *ᶠ₃₂ f32_of_u64 size; 2f32 *ᶠ₃₂ d /ᶠ₃₂ f32_of_u64 (largest 1u64 all) }
// The point of the ball under the mouse. Far from the middle, it is on a surface that goes on smoothly from the ball, and comes back to it.
val on_ball : box ⇒ place ⇒ vector32 = fun b p {
  let all = smallest b.width b.height; let x = from_middle p.x b.left b.width all; let y = 0f32 -ᶠ₃₂ from_middle p.y b.top b.height all;
  let d = x *ᶠ₃₂ x +ᶠ₃₂ y *ᶠ₃₂ y; let z = if d <ᶠ₃₂ 0.5f32 { f32_sqrt (1f32 -ᶠ₃₂ d) } else { 0.5f32 /ᶠ₃₂ f32_sqrt d };
  unit32 { x = x, y = y, z = z } }
// The angle is twice the one between both points: then the rotation does not depend on the way of the mouse, only on its two ends.
val rotation_between : vector32 ⇒ vector32 ⇒ rotation = fun p q { { axis = cross32 p q, cosine = dot32 p q } }
val turned_vector : rotation ⇒ vector32 ⇒ vector32 = fun r v {
  let u = scale32 2f32 (cross32 r.axis v); along32 (along32 v r.cosine u) 1f32 (cross32 r.axis u) }

// The directions after the rotation of what is seen. They are made orthogonal again, so the errors do not grow.
val turned : rotation ⇒ frame ⇒ frame = fun r f {
  // the lines of the inverse rotation
  let back : rotation = { axis = scale32 -1f32 r.axis, cosine = r.cosine };
  let mixed = fun v { let c = turned_vector back v; along32 (along32 (scale32 c.x f.right) c.y f.up) c.z f.near };
  let near = unit32 (mixed (xyz 0f32 0f32 1f32)); let right = mixed (xyz 1f32 0f32 0f32);
  let right = unit32 (along32 right (0f32 -ᶠ₃₂ dot32 right near) near); { right = right, up = cross32 near right, near = near } }
// The object [c] also sends the rotations. [stop] is sent at the end.
val trackball : ∀s m, (rotation ⇒ m) ⇒ m ⇒ control⟨s,m⟩ ⇒ control⟨both⟨grip,s⟩,m⟩ = fun send stop c {
  dragged (fun b p q { send (rotation_between (on_ball b p) (on_ball b q)) }) stop c }

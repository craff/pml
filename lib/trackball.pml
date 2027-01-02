// The rotations by the mouse: a ball that turns in the window, or a picture that turns as if it was in a ball.
include lib.bool
include lib.option
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.int64
include lib.float32
include lib.shader
include lib.scene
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

//// The ball ////////////////////////////////////////////////////////////////

type marks⟨v⟩ = { right : vector⟨v⟩ ; up : vector⟨v⟩ ; near : vector⟨v⟩ }
val marks_layout : layout⟨marks⟩ =
  { size = 9u64
  , write = fun u { u.right.x :: u.right.y :: u.right.z :: u.up.x :: u.up.y :: u.up.z :: u.near.x :: u.near.y :: u.near.z :: [] }
  , read = fun f {
      { right = { x = f 0u64, y = f 1u64, z = f 2u64 }, up = { x = f 3u64, y = f 4u64, z = f 5u64 }, near = { x = f 6u64, y = f 7u64, z = f 8u64 } } }
  , law = fun u d { qed } }
// A ball with eight sectors. The ends of the axes x, y and z are red, green and blue.
val marked_ball : shader⟨marks⟩ = fun o u x y {
  let v, b, p such that o : ops⟨v,b,p⟩; let zero = o.num 0f32; let one = o.num 1f32;
  let sum = fun (a:v) (b:v) (c:v) { o.add (o.add a b) c };
  o.share (o.sub one (o.add (o.mul x x) (o.mul y y))) (fun c {
  o.share (o.sqrt (o.choose (o.leq zero c) c zero)) (fun z {
  let on_axis = fun (r:v) (s:v) (t:v) { sum (o.mul x r) (o.mul y s) (o.mul z t) };
  o.share (on_axis u.right.x u.up.x u.near.x) (fun a { o.share (on_axis u.right.y u.up.y u.near.y) (fun b { o.share (on_axis u.right.z u.up.z u.near.z) (fun c1 {
  let thin = fun (a:v) { o.leq (o.mul a a) (o.num 0.0006f32) }; let end_of = fun (a:v) { o.leq (o.num 0.95f32) a };
  let color = fun (r:v) (g:v) (b0:v) (dark:v) (pale:v) {
    let sector = o.choose (o.leq zero (o.mul a (o.mul b c1))) dark pale;
    o.choose (end_of a) r (o.choose (end_of b) g (o.choose (end_of c1) b0 (o.choose (thin a) (o.num 0.25f32) (o.choose (thin b) (o.num 0.25f32) (o.choose (thin c1) (o.num 0.25f32) sector))))) };
  o.share (sum (o.num 0.35f32) (o.mul (o.num 0.5f32) z) (o.mul (o.num 0.2f32) (o.sub y x))) (fun light {
  let n = fun k { o.num k };
  o.place (o.leq zero c) (o.num 0.5f32)
    (o.rgb (o.mul light (color (n 0.95f32) (n 0.1f32) (n 0.15f32) (n 0.45f32) (n 0.95f32)))
       (o.mul light (color (n 0.15f32) (n 0.7f32) (n 0.25f32) (n 0.62f32) (n 0.96f32)))
       (o.mul light (color (n 0.15f32) (n 0.15f32) (n 0.9f32) (n 0.85f32) (n 1f32)))) }) }) }) }) }) }) }

val ball_brush : brush⟨marks⟩ = new_brush marked_ball marks_layout 0u64

// The biggest square in the middle of [b].
val middle_square : box ⇒ box = fun b {
  let n = smallest b.width b.height; { left = middle_of b.left b.width n, top = middle_of b.top b.height n, width = n, height = n } }
val ball_picture : ∀m, uint64 ⇒ frame ⇒ control⟨{},m⟩ = fun n f {
  let ball : object⟨{}⟩ = { brush = ball_brush, values = { right = f.right, up = f.up, near = f.near }, click = None };
  { start = {}, writes = no_writes, width = fun _ _ { rigid n }, height = fun _ _ _ { rigid n }
  , draw = fun _ b clip _ { drawn (common clip b) Scene[{ box = middle_square b, grain = 1u64, smooth = true, scene = ball :: [] }] :: [] }
  , react = fun _ _ _ s { nothing s } } }
// The ball shows the directions [f], and the mouse turns it. [n] is its number of pixels.
val ball : ∀m, uint64 ⇒ frame ⇒ (rotation ⇒ m) ⇒ m ⇒ control⟨both⟨grip,{}⟩,m⟩ = fun n f send stop { trackball send stop (ball_picture n f) }

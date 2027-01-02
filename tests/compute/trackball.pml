// The rotations of the trackball, compared to what they must be.
include lib.bool
include lib.list
include lib.uint64
include lib.float32
include lib.event
include lib.drawing
include lib.vector32
include lib.trackball

val near32 : float32 ⇒ float32 ⇒ bool = fun x y { let d = x -ᶠ₃₂ y; d <ᶠ₃₂ 0.00001f32 && -0.00001f32 <ᶠ₃₂ d }
val close_to : vector32 ⇒ vector32 ⇒ bool = fun u v { near32 u.x v.x && near32 u.y v.y && near32 u.z v.z }
val same_frame : frame ⇒ frame ⇒ bool = fun f g { close_to f.right g.right && close_to f.up g.up && close_to f.near g.near }
val answer : bool ⇒ {} = fun b { if b { print " ok\n" } else { print " wrong\n" } }

val b : box = { left = 10u64, top = 20u64, width = 300u64, height = 200u64 }
val at_place : uint64 ⇒ uint64 ⇒ place = fun x y { { x = x, y = y } }
val middle : place = at_place 160u64 120u64
val move : place ⇒ place ⇒ frame ⇒ frame = fun p q f { turned (rotation_between (on_ball b p) (on_ball b q)) f }
// The mouse goes through all these places.
val rec way : place ⇒ list⟨place⟩ ⇒ frame ⇒ frame = fun p l f { case l { [] → f | q :: l → way q l (move p q f) } }

val main : {} =
  print "middle"; answer (close_to (on_ball b middle) (xyz 0f32 0f32 1f32));
  print "not moved"; answer (same_frame (move middle middle first_frame) first_frame);
  let p = at_place 200u64 90u64; let q = at_place 100u64 60u64; let r = at_place 305u64 25u64;
  print "the same place again"; answer (same_frame (way middle (p :: q :: r :: middle :: []) first_frame) first_frame);
  print "only the ends"; answer (same_frame (way middle (p :: q :: r :: []) first_frame) (move middle r first_frame));
  // the mouse goes to the right by half of the angle whose sine is 1/2: the picture turns by 60 degrees
  let f = move middle (at_place 210u64 120u64) first_frame;
  print "to the right"; answer (same_frame f { right = xyz 0.5f32 0f32 0.8660254f32, up = xyz 0f32 1f32 0f32, near = xyz -0.8660254f32 0f32 0.5f32 });
  // the same with the top of the ball
  let f = move middle (at_place 160u64 70u64) first_frame;
  print "up"; answer (same_frame f { right = xyz 1f32 0f32 0f32, up = xyz 0f32 0.5f32 0.8660254f32, near = xyz 0f32 -0.8660254f32 0.5f32 });
  // a point in front of the ball goes up
  let seen = dot32 f.up (xyz 0f32 0f32 1f32); print "the front goes up"; answer (0f32 <ᶠ₃₂ seen)

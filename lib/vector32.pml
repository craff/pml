// Vectors of the space.
include lib.bool
include lib.float32

type vector⟨v⟩ = { x : v ; y : v ; z : v }
type vector32 = vector⟨float32⟩
val xyz : float32 ⇒ float32 ⇒ float32 ⇒ vector32 = fun x y z { { x = x, y = y, z = z } }
val dot32 : vector32 ⇒ vector32 ⇒ float32 = fun s t { s.x *ᶠ₃₂ t.x +ᶠ₃₂ s.y *ᶠ₃₂ t.y +ᶠ₃₂ s.z *ᶠ₃₂ t.z }
val cross32 : vector32 ⇒ vector32 ⇒ vector32 = fun s t {
  { x = s.y *ᶠ₃₂ t.z -ᶠ₃₂ s.z *ᶠ₃₂ t.y, y = s.z *ᶠ₃₂ t.x -ᶠ₃₂ s.x *ᶠ₃₂ t.z, z = s.x *ᶠ₃₂ t.y -ᶠ₃₂ s.y *ᶠ₃₂ t.x } }
val along32 : vector32 ⇒ float32 ⇒ vector32 ⇒ vector32 = fun s k t { { x = s.x +ᶠ₃₂ k *ᶠ₃₂ t.x, y = s.y +ᶠ₃₂ k *ᶠ₃₂ t.y, z = s.z +ᶠ₃₂ k *ᶠ₃₂ t.z } }
val scale32 : float32 ⇒ vector32 ⇒ vector32 = fun k s { { x = k *ᶠ₃₂ s.x, y = k *ᶠ₃₂ s.y, z = k *ᶠ₃₂ s.z } }
val unit32 : vector32 ⇒ vector32 = fun s { let r = dot32 s s; if r =?ᶠ₃₂ 0f32 { s } else { scale32 (1f32 /ᶠ₃₂ f32_sqrt r) s } }

// The directions of the picture: right, up and to the eye.
type frame = { right : vector32 ; up : vector32 ; near : vector32 }
val first_frame : frame = { right = xyz 1f32 0f32 0f32, up = xyz 0f32 1f32 0f32, near = xyz 0f32 0f32 1f32 }

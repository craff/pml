// The usual solids, and a scene as an object of lib/scene.pml.
include lib.bool
include lib.option
include lib.nat
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.float32
include lib.float64
include lib.functions
include lib.shader
include lib.shader_row
include lib.picture
include lib.scene
include lib.space

type vector32 = vector⟨float32⟩
type quadric32 = quadric⟨float32⟩
type material32 = material⟨float32⟩
val dot32 : vector32 ⇒ vector32 ⇒ float32 = fun s t { s.x *ᶠ₃₂ t.x +ᶠ₃₂ s.y *ᶠ₃₂ t.y +ᶠ₃₂ s.z *ᶠ₃₂ t.z }
val cross32 : vector32 ⇒ vector32 ⇒ vector32 = fun s t {
  { x = s.y *ᶠ₃₂ t.z -ᶠ₃₂ s.z *ᶠ₃₂ t.y, y = s.z *ᶠ₃₂ t.x -ᶠ₃₂ s.x *ᶠ₃₂ t.z, z = s.x *ᶠ₃₂ t.y -ᶠ₃₂ s.y *ᶠ₃₂ t.x } }
val along32 : vector32 ⇒ float32 ⇒ vector32 ⇒ vector32 = fun s k t { { x = s.x +ᶠ₃₂ k *ᶠ₃₂ t.x, y = s.y +ᶠ₃₂ k *ᶠ₃₂ t.y, z = s.z +ᶠ₃₂ k *ᶠ₃₂ t.z } }
val scale32 : float32 ⇒ vector32 ⇒ vector32 = fun k s { { x = k *ᶠ₃₂ s.x, y = k *ᶠ₃₂ s.y, z = k *ᶠ₃₂ s.z } }
val unit32 : vector32 ⇒ vector32 = fun s { let r = dot32 s s; if r =?ᶠ₃₂ 0f32 { s } else { scale32 (1f32 /ᶠ₃₂ f32_sqrt r) s } }

//// Surfaces: each one is negative on one side //////////////////////////////

// p + k q
val mix_surfaces : quadric32 ⇒ float32 ⇒ quadric32 ⇒ quadric32 = fun p k q {
  let f = fun x y { x +ᶠ₃₂ k *ᶠ₃₂ y };
  { xx = f p.xx q.xx, yy = f p.yy q.yy, zz = f p.zz q.zz, xy = f p.xy q.xy, yz = f p.yz q.yz, zx = f p.zx q.zx
  , a = f p.a q.a, b = f p.b q.b, c = f p.c q.c, d = f p.d q.d } }
val opposite : quadric32 ⇒ quadric32 = fun p { mix_surfaces p -2f32 p }
// The plane by [p], and the points that are not on the side of [normal].
val plane : vector32 ⇒ vector32 ⇒ quadric32 = fun p normal {
  { xx = 0f32, yy = 0f32, zz = 0f32, xy = 0f32, yz = 0f32, zx = 0f32, a = normal.x, b = normal.y, c = normal.z, d = 0f32 -ᶠ₃₂ dot32 p normal } }
// The square of the distance to a plane by [p], if the length of [u] is 1.
val square_plane : vector32 ⇒ vector32 ⇒ quadric32 = fun p u {
  let d = 0f32 -ᶠ₃₂ dot32 p u; let two = fun x y { 2f32 *ᶠ₃₂ x *ᶠ₃₂ y };
  { xx = u.x *ᶠ₃₂ u.x, yy = u.y *ᶠ₃₂ u.y, zz = u.z *ᶠ₃₂ u.z, xy = two u.x u.y, yz = two u.y u.z, zx = two u.z u.x
  , a = two u.x d, b = two u.y d, c = two u.z d, d = d *ᶠ₃₂ d } }
val sphere : vector32 ⇒ float32 ⇒ quadric32 = fun c r {
  { xx = 1f32, yy = 1f32, zz = 1f32, xy = 0f32, yz = 0f32, zx = 0f32
  , a = -2f32 *ᶠ₃₂ c.x, b = -2f32 *ᶠ₃₂ c.y, c = -2f32 *ᶠ₃₂ c.z, d = dot32 c c -ᶠ₃₂ r *ᶠ₃₂ r } }
// Around the line by [p] in the direction [axis]: the points at the distance [r], and the ones in the direction that makes an angle whose
// tangent is [slope].
val cylinder : vector32 ⇒ vector32 ⇒ float32 ⇒ quadric32 = fun p axis r { mix_surfaces (sphere p r) -1f32 (square_plane p (unit32 axis)) }
val cone : vector32 ⇒ vector32 ⇒ float32 ⇒ quadric32 = fun p axis slope {
  mix_surfaces (sphere p 0f32) (-1f32 -ᶠ₃₂ slope *ᶠ₃₂ slope) (square_plane p (unit32 axis)) }

//// Solids //////////////////////////////////////////////////////////////////

val colored : float32 ⇒ float32 ⇒ float32 ⇒ material32 = fun r g b { { red = r, green = g, blue = b, shine = 0.4f32, mirror = 0f32 } }
val polished : float32 ⇒ material32 ⇒ material32 = fun m p { { p with mirror = m } }
val solid_of : quadric32 ⇒ list⟨quadric32⟩ ⇒ material32 ⇒ solid⟨float32⟩ = fun s l p { { surface = s, inside = l, material = p } }
// All the sides of the part of the space where the surfaces are negative.
val rec sides : list⟨quadric32⟩ ⇒ list⟨quadric32⟩ ⇒ material32 ⇒ list⟨solid⟨float32⟩⟩ = fun before l p {
  case l { [] → [] | s :: l → solid_of s (rev_app before l) p :: sides (s :: before) l p } }
val convex : list⟨quadric32⟩ ⇒ material32 ⇒ list⟨solid⟨float32⟩⟩ = fun l p { sides [] l p }
// A brick between two corners, and a cylinder with its ends between two points.
val brick : vector32 ⇒ vector32 ⇒ material32 ⇒ list⟨solid⟨float32⟩⟩ = fun p q m {
  let f : vector32 ⇒ float32 ⇒ float32 ⇒ float32 ⇒ quadric32 = fun c x y z { plane c { x = x, y = y, z = z } };
  convex (f p -1f32 0f32 0f32 :: f p 0f32 -1f32 0f32 :: f p 0f32 0f32 -1f32 :: f q 1f32 0f32 0f32 :: f q 0f32 1f32 0f32 :: f q 0f32 0f32 1f32 :: []) m }
val tube : vector32 ⇒ vector32 ⇒ float32 ⇒ material32 ⇒ list⟨solid⟨float32⟩⟩ = fun p q r m {
  let u = along32 q -1f32 p; convex (cylinder p u r :: plane p (scale32 -1f32 u) :: plane q u :: []) m }

// The camera at [eye] looks at [to], with the top of the picture along y. [size] is half of the height of what is seen at the
// distance 1, and [ratio] is the width of the picture divided by its height.
val look_at : vector32 ⇒ vector32 ⇒ float32 ⇒ float32 ⇒ camera⟨float32⟩ = fun eye to size ratio {
  let ahead = unit32 (along32 to -1f32 eye); let right = unit32 (cross32 ahead { x = 0f32, y = 1f32, z = 0f32 }); let up = cross32 right ahead;
  { eye = eye, ahead = ahead, right = scale32 (ratio *ᶠ₃₂ size) right, up = scale32 size up } }

val object_of : ∀m, ∀u:ο→ο, shader⟨u⟩ ⇒ layout⟨u⟩ ⇒ u⟨float32⟩ ⇒ option⟨m⟩ ⇒ object⟨m⟩ = fun s l u c { { shape = s, layout = l, values = u, clear = 0u64, click = c } }
// The camera turns around [to], at the distance [r]: [turn] is an angle around y, and [tilt] the one from the floor.
val turn_around : vector32 ⇒ float32 ⇒ float64 ⇒ float64 ⇒ float32 ⇒ float32 ⇒ camera⟨float32⟩ = fun to r turn tilt size ratio {
  let f = fun x { r *ᶠ₃₂ f32_of_f64 x }; let flat = cos tilt;
  look_at { x = to.x +ᶠ₃₂ f (flat *ᶠ sin turn), y = to.y +ᶠ₃₂ f (sin tilt), z = to.z +ᶠ₃₂ f (flat *ᶠ cos turn) } to size ratio }

// The scene is drawn by one shader, which stays the same when the solids move.
val space_object : ∀m, quality ⇒ space⟨float32⟩ ⇒ option⟨m⟩ ⇒ option⟨object⟨m⟩⟩ = fun quality s click {
  let l = write_space s; let n = length l; let form = map form_of s.solids; let rays = (quality.mirrors + 1u64) * (if quality.shadows { 2u64 } else { 1u64 });
  if room 0u64 n {
    let shape : shader⟨row⟨n⟩⟩ = trace quality form rays; let layout : layout⟨row⟨n⟩⟩ = row_layout n {} (length_of l); let u : row⟨n,float32⟩ = l;
    Some[object_of shape layout u click]
  } else { None } }

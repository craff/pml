// A scene: objects, each one with its shader and its variables. The nearest one hides the others, except if it is transparent, and a click
// gives the message of the nearest object.
include lib.bool
include lib.option
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.uint64_rec
include lib.float32
include lib.string
include lib.shader
include lib.picture

// [clear] is 0 for an object that is not transparent, and otherwise the number of its points that can be on the same ray, for example 2 for a
// ball: its shader gives the first one behind [behind].
// [text] and [layered] are the program for the card, without and with transparent objects. They are computed when they are needed, and only once: a
// program that moves its objects should make a brush once, and give it other values.
type brush⟨u⟩ = { shape : shader⟨u⟩ ; layout : layout⟨u⟩ ; clear : uint64 ; text : lazy⟨str⟩ ; layered : lazy⟨str⟩ }
val new_brush : ∀u:ο→ο, shader⟨u⟩ ⇒ layout⟨u⟩ ⇒ uint64 ⇒ brush⟨u⟩ = fun s l n {
  { shape = s, layout = l, clear = n, text = lazy { glsl false l s }, layered = lazy { glsl true l s } } }
// The values of type [m] are the messages of the user. An object without message hides the ones behind it too.
type object⟨m⟩ = ∃u:ο→ο, { brush : brush⟨u⟩ ; values : u⟨float32⟩ ; click : option⟨m⟩ }
type scene⟨m⟩ = list⟨object⟨m⟩⟩

val point_of : ∀m, object⟨m⟩ ⇒ float32 ⇒ float32 ⇒ pixel = fun o x y { color_at o.brush.shape o.values x y }

// What is seen at the point (x, y): an object, and its color at this point.
type seen⟨m,x:τ,y:τ⟩ = [ Nothing ; Object of (∃o p, { object : o∈object⟨m⟩ ; point : p∈(pixel | p ≡ point_of o x y) }) ]
val depth_of : ∀m, ∀x y∈float32, seen⟨m,x,y⟩ ⇒ float32 = fun x y s { case s { Nothing → 1f32 | Object[r] → r.point.depth } }
val nearer : ∀m, ∀x y∈float32, object⟨m⟩ ⇒ seen⟨m,x,y⟩ ⇒ seen⟨m,x,y⟩ = fun x y o s {
  let p = point_of o x y;
  if p.inside { if p.depth <ᶠ₃₂ depth_of x y s { Object[{ object = o, point = p }] } else { s } } else { s } }
val rec look_from : ∀m, ∀x y∈float32, scene⟨m⟩ ⇒ seen⟨m,x,y⟩ ⇒ seen⟨m,x,y⟩ = fun x y l s {
  case l { [] → s | o :: l → look_from x y l (nearer x y o s) } }
// The nearest object, and the first one of the list if two are at the same distance.
val look : ∀m, scene⟨m⟩ ⇒ ∀x y∈float32, seen⟨m,x,y⟩ = fun l x y { look_from x y l Nothing }

// The picture and the click use the same function: the object that receives the click is the one whose color is shown.
val color_of : ∀m, pixel ⇒ ∀x y∈float32, seen⟨m,x,y⟩ ⇒ pixel = fun background x y s { case s { Nothing → background | Object[r] → r.point } }
val click_of : ∀m, ∀x y∈float32, seen⟨m,x,y⟩ ⇒ option⟨m⟩ = fun x y s { case s { Nothing → None | Object[r] → r.object.click } }

//// Transparent objects /////////////////////////////////////////////////////

// The number of layers to draw: one if nothing is transparent, and at most 8.
val rec clear_points : ∀m, scene⟨m⟩ ⇒ uint64 = fun l { case l { [] → 0u64 | o :: l → o.brush.clear + clear_points l } }
val layers_of : ∀m, scene⟨m⟩ ⇒ uint64 = fun l { let n = clear_points l; if n ≤ 7u64 { n + 1u64 } else { 8u64 } }
// The nearest point behind the depth [z].
val rec nearest_behind : ∀m, scene⟨m⟩ ⇒ float32 ⇒ float32 ⇒ float32 ⇒ pixel ⇒ pixel = fun l z x y best {
  case l { [] → best | o :: l →
    let p = color_behind z o.brush.shape o.values x y; nearest_behind l z x y (if p.inside && (not best.inside || p.depth <ᶠ₃₂ best.depth) { p } else { best }) } }
// The point [p] behind what is already seen: the colors of [front] are multiplied by its opacity.
val put_behind : pixel ⇒ pixel ⇒ pixel = fun front p {
  let left = (1f32 -ᶠ₃₂ front.opacity) *ᶠ₃₂ p.opacity; let mix = fun a b { a +ᶠ₃₂ left *ᶠ₃₂ b };
  let o = run_ops; o.clear (front.opacity +ᶠ₃₂ left) (o.place true p.depth (o.rgb (mix front.r p.r) (mix front.g p.g) (mix front.b p.b))) }
val rec #loop shine : ∀m, ∀o, sized64⟨o⟩ ⇒ scene⟨m⟩ ⇒ float32 ⇒ float32 ⇒ pixel ⇒ pixel = fun k l x y front {
  case k { 0u64 → front | k + 1u64 →
    if 0.998f32 <ᶠ₃₂ front.opacity { front } else {
    let p = nearest_behind l front.depth x y black; if p.inside { shine k l x y (put_behind front p) } else { front } } } }
// The color of a point. It is multiplied by the opacity, which is less than 1 if the background is seen through the objects.
val scene_point : ∀m, pixel ⇒ scene⟨m⟩ ⇒ float32 ⇒ float32 ⇒ pixel = fun background l x y {
  let p = color_of background x y (look l x y); let n = layers_of l;
  if n =? 1u64 || not p.inside { p } else {
    let nothing : pixel = { r = 0f32, g = 0f32, b = 0f32, inside = true, depth = 0f32, opacity = 0f32 }; shine (sized (n - 1u64)) l x y (put_behind nothing p) } }
val draw_scene : ∀m, pixel ⇒ scene⟨m⟩ ⇒ uint64 ⇒ uint64 ⇒ picture = fun background l w h {
  draw_function (fun x y { scene_point background l x y }) w h }
// The pixel number [i] of the line number [j], from the top.
val click_scene : ∀m, scene⟨m⟩ ⇒ uint64 ⇒ uint64 ⇒ uint64 ⇒ uint64 ⇒ option⟨m⟩ = fun l w h i j {
  let x = coordinate i w; let y = 0f32 -ᶠ₃₂ coordinate j h; click_of x y (look l x y) }
// The same scene with other messages.
val map_scene : ∀m n, (m ⇒ n) ⇒ scene⟨m⟩ ⇒ scene⟨n⟩ = fun f l {
  map (fun o { { brush = o.brush, values = o.values, click = map_option f o.click } }) l }

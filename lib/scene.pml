// A scene: objects, each one with its shader and its variables. The nearest one hides the others, and a click gives the message
// of the object that is seen.
include lib.bool
include lib.option
include lib.list
include lib.uint64
include lib.float32
include lib.shader
include lib.picture

// The values of type [m] are the messages of the user. An object without message hides the ones behind it too.
type object⟨m⟩ = ∃u:ο→ο, { shape : shader⟨u⟩ ; layout : layout⟨u⟩ ; values : u⟨float32⟩ ; click : option⟨m⟩ }
type scene⟨m⟩ = list⟨object⟨m⟩⟩

val point_of : ∀m, object⟨m⟩ ⇒ float32 ⇒ float32 ⇒ pixel = fun o x y { color_at o.shape o.values x y }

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
val draw_scene : ∀m, pixel ⇒ scene⟨m⟩ ⇒ uint64 ⇒ uint64 ⇒ picture = fun background l w h {
  draw_function (fun x y { color_of background x y (look l x y) }) w h }
// The pixel number [i] of the line number [j], from the top.
val click_scene : ∀m, scene⟨m⟩ ⇒ uint64 ⇒ uint64 ⇒ uint64 ⇒ uint64 ⇒ option⟨m⟩ = fun l w h i j {
  let x = coordinate i w; let y = 0f32 -ᶠ₃₂ coordinate j h; click_of x y (look l x y) }
// The same scene with other messages.
val map_scene : ∀m n, (m ⇒ n) ⇒ scene⟨m⟩ ⇒ scene⟨n⟩ = fun f l {
  map (fun o { { shape = o.shape, layout = o.layout, values = o.values, click = map_option f o.click } }) l }

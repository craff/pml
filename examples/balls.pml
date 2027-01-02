// A scene with two balls in front of a wall. Each ball is a message for the program.
include lib.bool
include lib.option
include lib.list
include lib.uint64
include lib.float32
include lib.shader
include lib.picture
include lib.scene

type ball_of⟨v⟩ = { cx : v ; cy : v ; far : v ; size : v ; red : v ; green : v ; blue : v }
// The distance goes from 0 to 1. The light comes from the left, above.
val ball : shader⟨ball_of⟩ = fun o u x y {
  let one = o.num 1f32;
  o.share (o.div (o.sub x u.cx) u.size) (fun a { o.share (o.div (o.sub y u.cy) u.size) (fun b {
  o.share (o.sub one (o.add (o.mul a a) (o.mul b b))) (fun c {
  let inside = o.leq (o.num 0f32) c;
  o.share (o.sqrt (o.choose inside c (o.num 0f32))) (fun z {
  o.share (o.add (o.num 0.3f32) (o.mul (o.num 0.5f32) (o.add z (o.sub (o.mul b (o.num 0.6f32)) (o.mul a (o.num 0.6f32)))))) (fun light {
  o.place inside (o.sub u.far (o.mul z u.size)) (o.rgb (o.mul light u.red) (o.mul light u.green) (o.mul light u.blue)) }) }) }) }) }) }
val ball_layout : layout⟨ball_of⟩ =
  { size = 7u64
  , write = fun u { u.cx :: u.cy :: u.far :: u.size :: u.red :: u.green :: u.blue :: [] }
  , read = fun f { { cx = f 0u64, cy = f 1u64, far = f 2u64, size = f 3u64, red = f 4u64, green = f 5u64, blue = f 6u64 } }
  , law = fun u d { qed } }
val wall : shader⟨none⟩ = fun o _ x y {
  o.place (o.leq (o.num 0f32) (o.num 1f32)) (o.num 0.9f32) (o.rgb (o.num 0.2f32) (o.num 0.2f32) (o.add (o.num 0.4f32) (o.mul y (o.num 0.2f32)))) }

val ball_brush : brush⟨ball_of⟩ = new_brush ball ball_layout 0u64
val wall_brush : brush⟨none⟩ = new_brush wall no_layout 0u64

type message = [ Red ; Green ]
// The size of each ball is the document.
type sizes = { red : float32 ; green : float32 }
val balls : sizes ⇒ scene⟨message⟩ = fun d {
  let o1 : object⟨message⟩ = { brush = wall_brush, values = {}, click = None };
  let o2 : object⟨message⟩ = { brush = ball_brush, click = Some[Red]
    , values = { cx = -0.2f32, cy = 0.1f32, far = 0.6f32, size = d.red, red = 1f32, green = 0.3f32, blue = 0.2f32 } };
  let o3 : object⟨message⟩ = { brush = ball_brush, click = Some[Green]
    , values = { cx = 0.3f32, cy = -0.1f32, far = 0.7f32, size = d.green, red = 0.2f32, green = 0.9f32, blue = 0.3f32 } };
  o1 :: o2 :: o3 :: [] }
val step : message ⇒ sizes ⇒ sizes = fun m d {
  case m { Red → { red = d.red *ᶠ₃₂ 0.9f32, green = d.green } | Green → { red = d.red, green = d.green *ᶠ₃₂ 0.9f32 } } }

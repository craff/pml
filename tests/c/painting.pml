// The same drawings, with the quick ways and without them.
include lib.bool
include lib.list
include lib.uint8
include lib.uint64
include lib.uint64_proofs
include lib.float32
include lib.array
include lib.string
include lib.chars
include lib.file
include lib.picture
include lib.scene
include lib.font
include lib.drawing

val colored : uint64 ⇒ uint64 ⇒ uint64 ⇒ color = fun r g b { { red = r, green = g, blue = b } }
val slow_form : picture ⇒ drawing ⇒ picture = fun p d {
  case d.form {
    Plate[q]   → paint (common d.clip q.box) (draw_plate q) p
    Picture[q] → put_picture d.clip q.box q.grain q.picture p
    Text[_]    → p
    Scene[_]   → p
    Pointer[_] → p } }
val box_at : uint64 ⇒ uint64 ⇒ uint64 ⇒ uint64 ⇒ box = fun x y w h { { left = x, top = y, width = w, height = h } }
val plate_at : box ⇒ float32 ⇒ form = fun b r { Plate[{ box = b, high = colored 250u64 200u64 10u64, low = colored 20u64 30u64 90u64, border = colored 1u64 2u64 3u64, round = r }] }
val all : box = box_at 0u64 0u64 90u64 60u64
val near_all : box = box_at 7u64 9u64 70u64 41u64
// Opaque, transparent, and between both.
val points : picture = { width = 30u64, height = 20u64, bytes = array_init 0u64 2399u64 (fun i { let k = i / 4u64 % 7u64; u8_of_u64 (if i % 4u64 =? 3u64 { if k < 3u64 { 255u64 } else { if k < 5u64 { 0u64 } else { 40u64 * k } } } else { i % 200u64 }) }) }
val forms : list⟨form⟩ =
  plate_at (box_at 0u64 0u64 90u64 60u64) 0f32 :: plate_at (box_at 5u64 5u64 60u64 30u64) 4f32 :: plate_at (box_at 20u64 30u64 22u64 25u64) 11f32
  :: plate_at (box_at 70u64 10u64 50u64 80u64) 7.5f32 :: plate_at (box_at 3u64 40u64 5u64 5u64) 2f32 :: plate_at (box_at (0u64 - 10u64) (0u64 - 5u64) 40u64 20u64) 6f32
  :: Picture[{ box = box_at 2u64 3u64 30u64 20u64, grain = 1u64, picture = points }] :: Picture[{ box = box_at 75u64 50u64 30u64 20u64, grain = 1u64, picture = points }]
  :: Picture[{ box = box_at (0u64 - 4u64) (0u64 - 6u64) 30u64 20u64, grain = 1u64, picture = points }] :: []
val draw_with : (picture ⇒ drawing ⇒ picture) ⇒ box ⇒ form ⇒ picture = fun f clip x { f (f (blank 90u64 60u64) { clip = all, form = plate_at all 0f32 }) { clip = clip, form = x } }
// A picture is drawn point by point as if each point was a square of one pixel.
val slow_picture : box ⇒ form ⇒ picture = fun clip x {
  case x {
    Picture[q] →
      let p = draw_with slow_form clip (plate_at (box_at 200u64 200u64 1u64 1u64) 0f32); let b = q.box; let t = q.picture;
      paint (common clip b) (fun x y {
        let i = 4u64 * ((y - b.top) * t.width + (x - b.left)); let c = u8_to_u64 (at t.bytes (i + 3u64));
        let f = fun k { let v = u8_to_u64 (at t.bytes (i + k)); if 0u64 < c && c < 255u64 { let n = v * 255u64 / c; if n ≤ 255u64 { n } else { 255u64 } } else { v } };
        { color = colored (f 2u64) (f 1u64) (f 0u64), cover = c } }) p
    Plate[_] → draw_with slow_form clip x | Text[_] → draw_with slow_form clip x | Scene[_] → draw_with slow_form clip x | Pointer[_] → draw_with slow_form clip x } }
val rec same_all : box ⇒ list⟨form⟩ ⇒ bool = fun clip l {
  case l { [] → true | x :: l → str_equal (draw_with draw_form clip x).bytes (slow_picture clip x).bytes && same_all clip l } }
val main : {} = if same_all all forms && same_all near_all forms { print "ok\n" } else { print "wrong\n" }

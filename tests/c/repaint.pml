// The parts of a window that are painted again after a change, put on the old picture, give the new one.
include lib.bool
include lib.list
include lib.uint64
include lib.uint64_rec
include lib.uint8
include lib.float32
include lib.string
include lib.string_print
include lib.chars
include lib.picture
include lib.pointer
include lib.font
include lib.drawing
include lib.repaint

val box_at : uint64 ⇒ uint64 ⇒ uint64 ⇒ uint64 ⇒ box = fun x y w h { { left = x, top = y, width = w, height = h } }
val grey : uint64 ⇒ color = fun n { { red = n, green = n / 2u64, blue = 255u64 - n } }
val plate_in : box ⇒ uint64 ⇒ float32 ⇒ drawing = fun b n r { { clip = box_at 2u64 1u64 90u64 56u64, form = Plate[{ box = b, high = grey n, low = grey (n / 2u64), border = grey 7u64, round = r }] } }
val all : box = whole 96u64 60u64
// The place of the second plate and the color of the last one change, and the scene is behind a hole.
val window : uint64 ⇒ uint64 ⇒ list⟨drawing⟩ = fun x n {
  plate_in all 200u64 0f32 :: { clip = all, form = Hole[box_at 30u64 5u64 40u64 30u64] } :: plate_in (box_at x 20u64 25u64 12u64) 90u64 5.5f32
  :: { clip = box_at x 0u64 9u64 9u64, form = Pointer[Hand] } :: plate_in (box_at 70u64 45u64 20u64 10u64) n 3f32 :: [] }
// The bytes of a part, in the picture of the window.
val rec #loop put_part : ∀o, sized64⟨o⟩ ⇒ box ⇒ str ⇒ str ⇒ str = fun k b s t {
  case k { 0u64 → t | k + 1u64 → let n = k.int; let line = 4u64 * b.width;
    if 0u64 < line { put_part k b s (put t (4u64 * (96u64 * (b.top + n / line) + b.left) + n % line) (at s n)) } else { t } } }
val put_parts : list⟨drawing⟩ ⇒ list⟨box⟩ ⇒ str ⇒ str = fun l m t {
  fold_left (fun (t:str) b { let p = paint_part l b; put_part (sized (4u64 * b.width * b.height)) b p.bytes t }) t m }
val same_after : list⟨drawing⟩ ⇒ list⟨drawing⟩ ⇒ bool = fun old new {
  let p = draw_all old 96u64 60u64; let q = draw_all new 96u64 60u64; str_equal (put_parts new (changed_boxes all old new []) p.bytes) q.bytes }
val count : list⟨box⟩ ⇒ uint64 = fun l { fold_left (fun n _ { n + 1u64 }) 0u64 l }
val main : {} =
  let a = window 10u64 30u64; let b = window 14u64 30u64; let c = window 48u64 130u64; let boxes = fun l m { count (changed_boxes all l m []) };
  let good = same_after a b && same_after a c && same_after c b && same_after a [] && same_after [] c && same_after a a;
  if good && boxes a a =? 0u64 && boxes a b =? 1u64 && boxes a c =? 2u64 && boxes a [] =? 1u64 { print "ok\n" } else { print "WRONG\n" }

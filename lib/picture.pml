// Pictures in memory, drawn by a shader without the graphics card.
include lib.bool
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.uint8
include lib.float32
include lib.array
include lib.string
include lib.chars
include lib.shader

// The pixels from left to right and from top to bottom, 4 bytes for each one: blue, green, red and 255.
type picture = { width : uint64 ; height : uint64 ; bytes : str }

val byte_of : float32 ⇒ uint8 = fun x { u8_of_u64 (f32_to_u64 (x *ᶠ₃₂ 255f32 +ᶠ₃₂ 0.5f32)) }
// The middle of the pixel number [i] among [n], from -1 to 1.
val coordinate : uint64 ⇒ uint64 ⇒ float32 = fun i n { (f32_of_u64 (2u64 * i + 1u64) /ᶠ₃₂ f32_of_u64 n) -ᶠ₃₂ 1f32 }

type state = { bytes : str ; at : uint64 }
val put : str ⇒ uint64 ⇒ uint8 ⇒ str = fun t i x { if inside t i { array_update t i x } else { t } }
// The pixels before the number [k] of the line [y], from the last one. [place] gives the coordinate of a column, or of a line.
val rec #loop draw_line : ∀o, sized64⟨o⟩ ⇒ (float32 ⇒ float32 ⇒ pixel) ⇒ (uint64 ⇒ float32) ⇒ float32 ⇒ uint64 ⇒ str ⇒ str = fun k f place y start t {
  case k {
    0u64     → t
    k + 1u64 →
      let p = f (place k.int) y; let i = start + 4u64 * k.int;
      let t = put t i (byte_of p.b); let t = put t (i + 1u64) (byte_of p.g); let t = put t (i + 2u64) (byte_of p.r);
      draw_line k f place y start (put t (i + 3u64) (if p.inside { byte_of p.opacity } else { 0u8 })) } }
val rec #loop draw_lines : ∀o, sized64⟨o⟩ ⇒ (float32 ⇒ float32 ⇒ pixel) ⇒ uint64 ⇒ (uint64 ⇒ float32) ⇒ (uint64 ⇒ float32) ⇒ uint64 ⇒ str ⇒ str =
  fun k f w column line first t {
    case k {
      0u64     → t
      k + 1u64 → draw_lines k f w column line first (draw_line (sized w) f column (line (first + k.int)) (4u64 * w * k.int) t) } }
val new_bytes : uint64 ⇒ str = fun n { array_make 0u64 (if n =? 0u64 { 0u64 } else { n - 1u64 }) 255u8 }
// Strips of 16 lines, which several threads compute. [rest] is the number of lines from [first].
val rec strips : ∀o, sized64⟨o⟩ ⇒ (float32 ⇒ float32 ⇒ pixel) ⇒ uint64 ⇒ (uint64 ⇒ float32) ⇒ (uint64 ⇒ float32) ⇒ uint64 ⇒ uint64 ⇒ list⟨lazy⟨str⟩⟩ =
  fun k f w column line first rest {
    case k {
      0u64     → []
      k + 1u64 →
        if rest =? 0u64 { [] } else {
          let n = if rest ≤ 16u64 { rest } else { 16u64 };
          (parallel { draw_lines (sized n) f w column line first (new_bytes (4u64 * w * n)) }) :: strips k f w column line (first + n) (rest - n) } } }
val squares : pos64 ⇒ uint64 ⇒ uint64 = fun grain n { (n + grain - 1u64) / grain }
// One point for each square of [grain] pixels. The last byte of a point is 0 where there is nothing.
val draw_points : pos64 ⇒ (float32 ⇒ float32 ⇒ pixel) ⇒ uint64 ⇒ uint64 ⇒ picture = fun grain f w h {
  let parts = squares grain; let place = fun n i { coordinate (i * grain + grain / 2u64) n };
  let c = parts w; let l = parts h;
  let all = strips (sized l) f c (place w) (fun i { 0f32 -ᶠ₃₂ place h i }) 0u64 l;
  { width = c, height = l, bytes = concat (map (fun s { force s }) all) } }
val draw_function : (float32 ⇒ float32 ⇒ pixel) ⇒ uint64 ⇒ uint64 ⇒ picture = fun f w h { draw_points 1u64 f w h }
val black : pixel = { r = 0f32, g = 0f32, b = 0f32, inside = false, depth = 1f32, opacity = 1f32 }
// Black where there is nothing.
val draw : ∀u:ο→ο, shader⟨u⟩ ⇒ u⟨float32⟩ ⇒ uint64 ⇒ uint64 ⇒ picture = fun s u w h {
  draw_function (fun x y { let p = color_at s u x y; if p.inside { p } else { black } }) w h }

// The format PPM, to look at a picture.
val ppm : picture ⇒ str = fun p {
  let n = 3u64 * p.width * p.height; let t = p.bytes;
  let data : str = if n =? 0u64 { "" } else { array_init 0u64 (n - 1u64) (fun i { at t (4u64 * (i / 3u64) + 2u64 - i % 3u64) }) };
  concat ("P6 " :: decimal p.width :: " " :: decimal p.height :: " 255\n" :: data :: []) }

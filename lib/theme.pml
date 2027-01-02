// The letters and the colors of an interface.
include lib.uint64
include lib.float32
include lib.font
include lib.drawing
include lib.control
include lib.fonts.sans
include lib.fonts.sans_bold
include lib.fonts.mono

val rgb : uint64 ⇒ uint64 ⇒ uint64 ⇒ color = fun r g b { { red = r, green = g, blue = b } }
// For letters of [size] pixels.
val light : float32 ⇒ theme = fun size {
  { face = face_of (open_font sans) size, bold = face_of (open_font sans_bold) size, mono = face_of (open_font mono) size
  , title = face_of (open_font sans_bold) (size *ᶠ₃₂ 1.4f32)
  , ink = rgb 25u64 25u64 30u64, faint = rgb 120u64 120u64 125u64, back = rgb 240u64 240u64 242u64, paper = rgb 255u64 255u64 255u64
  , border = rgb 150u64 150u64 158u64, up = rgb 253u64 253u64 254u64, down = rgb 205u64 207u64 212u64, hover = rgb 228u64 238u64 252u64
  , accent = rgb 40u64 105u64 200u64, chosen = rgb 180u64 210u64 250u64 } }

// For each letter of the fonts, the pixels cover the same area as the outline.
include lib.bool
include lib.list
include lib.uint8
include lib.uint64
include lib.uint64_proofs
include lib.uint64_rec
include lib.float32
include lib.array
include lib.string
include lib.string_print
include lib.chars
include lib.environment
include lib.font
include lib.fonts.sans
include lib.fonts.mono
val rec #loop area : list⟨edge⟩ ⇒ float32 ⇒ float32 = fun l s {
  case l { [] → s | e :: l → area l (s +ᶠ₃₂ 0.5f32 *ᶠ₃₂ (e.start.x +ᶠ₃₂ e.end.x) *ᶠ₃₂ (e.end.y -ᶠ₃₂ e.start.y)) } }
val rec #loop total : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ uint64 = fun k t s {
  case k { 0u64 → s | k + 1u64 → total k t (s + u8_to_u64 (at t k.int)) } }
val id : motion = { xx = 1f32, xy = 0f32, yx = 0f32, yy = 1f32, dx = 0f32, dy = 0f32 }
// The number of letters with a difference of more than 2%.
val rec #loop wrong : ∀o, sized64⟨o⟩ ⇒ font ⇒ float32 ⇒ uint64 ⇒ uint64 = fun k f size n {
  case k {
    0u64     → n
    k + 1u64 →
      let g = k.int; let s = size /ᶠ₃₂ f.em; let a = f32_abs (area (edges (sized 4u64) f g id []) 0f32) *ᶠ₃₂ s *ᶠ₃₂ s;
      let m = image_of f size g; let b = f32_of_u64 (total (sized (length m.cover)) m.cover 0u64) /ᶠ₃₂ 255f32;
      let bad = 0.02f32 *ᶠ₃₂ a +ᶠ₃₂ 0.3f32 <ᶠ₃₂ f32_abs (a -ᶠ₃₂ b);
      wrong k f size (if bad { n + 1u64 } else { n }) } }
val main : {} =
  let _ = variable "HOME"; let f = open_font sans; let g = open_font mono;
  let n = wrong (sized f.metrics) f 40f32 0u64; let m = wrong (sized 562u64) g 13f32 0u64;
  if n + m =? 0u64 { print "ok\n" } else { print_str (decimal n); print " "; print_str (decimal m); print "\n" }

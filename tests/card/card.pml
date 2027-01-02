// The card and the processor draw the same pictures, except for some pixels on the edges. It needs OpenGL, or the one that Mesa simulates.
include lib.bool
include lib.option
include lib.list
include lib.uint8
include lib.uint64
include lib.uint64_proofs
include lib.uint64_rec
include lib.float32
include lib.string
include lib.string_print
include lib.chars
include lib.shader
include lib.picture
include lib.scene
include lib.card
include examples.shaders
include examples.balls
include lib.solids
include examples.space

// The number of pixels with a difference of more than 2 for one color.
val far : uint64 ⇒ uint64 ⇒ bool = fun a b { if a ≤ b { 2u64 < b - a } else { 2u64 < a - b } }
val rec #loop differences : ∀o, sized64⟨o⟩ ⇒ str ⇒ str ⇒ uint64 ⇒ uint64 = fun k s t n {
  case k {
    0u64     → n
    k + 1u64 →
      let i = 4u64 * k.int; let bad = fun j { far (u8_to_u64 (at s (i + j))) (u8_to_u64 (at t (i + j))) };
      // the colors count only where there is something
      let same = at s (i + 3u64) =?₈ at t (i + 3u64); let empty = at s (i + 3u64) =?₈ 0u8;
      differences k s t (if same && (empty || not (bad 0u64 || bad 1u64 || bad 2u64)) { n } else { n + 1u64 }) } }
val compare_scene : ∀m, card ⇒ str ⇒ scene⟨m⟩ ⇒ꜝ {} = fun c name l {
  let w = 320u64; let h = 240u64; let r = card_scene c false l w h; let p = draw_points 1u64 (fun x y { color_of black x y (look l x y) }) w h;
  let n = differences (sized (w * h)) r.picture.bytes p.bytes 0u64;
  if r.good && n < 100u64 { print "ok " } else { print "WRONG " }; print_str name; print " "; print_str (decimal n); print "\n";
  if r.good { {} } else { print_str (card_message c) } }
// A smooth picture is the mean of 4 points of [p], which is twice as large: the number of bytes that are different.
val rec #loop far_means : ∀o, sized64⟨o⟩ ⇒ str ⇒ str ⇒ uint64 ⇒ uint64 ⇒ uint64 = fun k s p w bad {
  case k { 0u64 → bad | k + 1u64 →
    let n = k.int; let line = 4u64 * w; if 0u64 < line {
    let i = 4u64 * (2u64 * w * (2u64 * (n / line)) + 2u64 * (n % line / 4u64)) + n % 4u64;
    let a = fun j { u8_to_u64 (at p (i + j)) }; let sum = a 0u64 + a 4u64 + a (2u64 * line) + a (2u64 * line + 4u64);
    far_means k s p w (if far (u8_to_u64 (at s n)) ((sum + 2u64) / 4u64) { bad + 1u64 } else { bad }) } else { bad } } }
val compare_smooth : ∀m, card ⇒ str ⇒ scene⟨m⟩ ⇒ꜝ {} = fun c name l {
  let w = 320u64; let h = 240u64; let r = card_scene c true l w h; let q = card_scene c false l (2u64 * w) (2u64 * h);
  let n = far_means (sized (4u64 * w * h)) r.picture.bytes q.picture.bytes w 0u64;
  if r.good && q.good && n =? 0u64 { print "ok " } else { print "WRONG " }; print "smooth "; print_str name; print " "; print_str (decimal n); print "\n" }
val alone : ∀u:ο→ο, layout⟨u⟩ ⇒ shader⟨u⟩ ⇒ u⟨float32⟩ ⇒ scene⟨message⟩ = fun l s u {
  { shape = s, layout = l, values = u, click = None } :: [] }
val main : {} =
  let c = open_card {};
  if card_works c {
    compare_scene c "triangle" (alone no_layout triangle {}); compare_scene c "bands" (alone no_layout bands {});
    compare_scene c "round" (alone disk_layout round { cx = 0.25f32, cy = -0.5f32, size = 0.4f32 });
    compare_smooth c "round" (alone disk_layout round { cx = 0.25f32, cy = -0.5f32, size = 0.4f32 });
    compare_smooth c "scene" (balls { red = 0.5f32, green = 0.4f32 });
    compare_scene c "mandelbrot" (alone no_layout mandelbrot {}); compare_scene c "scene" (balls { red = 0.5f32, green = 0.4f32 });
    let camera = look_at (xyz 1f32 2.2f32 5f32) (xyz 0f32 0.6f32 0f32) 0.45f32 1.3333333f32;
    compare_scene c "space" (space_scene { shadows = false, mirrors = 0u64 } camera);
    compare_scene c "mirrors" (space_scene { shadows = true, mirrors = 2u64 } camera)
  } else { print_str (card_message c); print "\n" }

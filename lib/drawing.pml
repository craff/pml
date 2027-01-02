// What is drawn in a picture, in pixels from the top on the left: plates, texts, pictures and scenes. The last ones hide the first ones.
include lib.bool
include lib.option
include lib.list
include lib.uint8
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.int64
include lib.float32
include lib.array
include lib.string
include lib.chars
include lib.shader
include lib.picture
include lib.pointer
include lib.scene
include lib.font
include lib.utf8

// The positions are modulo 2^64, and compared as numbers with a sign: a letter may begin on the left of the picture.
infix (≤ₛ) = signed_leq priority 5 non associative
val (≤ₛ) : uint64 ⇒ uint64 ⇒ bool = fun a b { a + 9223372036854775808u64 ≤ b + 9223372036854775808u64 }
type box = { left : uint64 ; top : uint64 ; width : uint64 ; height : uint64 }
type color = { red : uint64 ; green : uint64 ; blue : uint64 }
val right : box ⇒ uint64 = fun b { b.left + b.width }
val bottom : box ⇒ uint64 = fun b { b.top + b.height }
val in_box : box ⇒ uint64 ⇒ uint64 ⇒ bool = fun b x y { b.left ≤ₛ x && not (right b ≤ₛ x) && b.top ≤ₛ y && not (bottom b ≤ₛ y) }
val smallest : uint64 ⇒ uint64 ⇒ uint64 = fun a b { if a ≤ₛ b { a } else { b } }
val largest : uint64 ⇒ uint64 ⇒ uint64 = fun a b { if a ≤ₛ b { b } else { a } }
val common : box ⇒ box ⇒ box = fun a b {
  let x = largest a.left b.left; let y = largest a.top b.top;
  let r = smallest (right a) (right b); let d = smallest (bottom a) (bottom b);
  { left = x, top = y, width = if r ≤ₛ x { 0u64 } else { r - x }, height = if d ≤ₛ y { 0u64 } else { d - y } } }
val whole : uint64 ⇒ uint64 ⇒ box = fun w h { { left = 0u64, top = 0u64, width = w, height = h } }

//// Letters /////////////////////////////////////////////////////////////////

// A font for one size. The image of a letter is computed the first time.
type face = { font : font ; size : float32 ; above : uint64 ; line : uint64 ; images : array⟨uint64,lazy⟨image⟩⟩ }
val face_of : font ⇒ float32 ⇒ face = fun f size {
  let scale = size /ᶠ₃₂ f.em; let above = f32_to_u64 (scale *ᶠ₃₂ f.above +ᶠ₃₂ 0.5f32);
  { font = f, size = size, above = above, line = above + f32_to_u64 (scale *ᶠ₃₂ f.below +ᶠ₃₂ 0.5f32)
  , images = array_init 0u64 (if f.metrics =? 0u64 { 0u64 } else { f.metrics - 1u64 }) (fun g { lazy { image_of f size g } }) } }
val image_in : face ⇒ uint64 ⇒ image = fun f g { if inside f.images g { force (array_get f.images g) } else { image_of f.font f.size g } }

// The image of a letter and where it begins.
type letter_place = { image : image ; x : uint64 }
type line_of_text = { letters : list⟨letter_place⟩ ; width : float32 }
val rec #loop place_letters : face ⇒ list⟨uint64⟩ ⇒ float32 ⇒ list⟨letter_place⟩ ⇒ line_of_text = fun f l x r {
  case l {
    []     → { letters = r, width = x }
    c :: l →
      let g = form_of f.font c; let r : list⟨letter_place⟩ = { image = image_in f g, x = f32_to_u64 (x +ᶠ₃₂ 0.5f32) } :: r;
      place_letters f l (x +ᶠ₃₂ advance f.font f.size g) r } }
val line_of : face ⇒ str ⇒ line_of_text = fun f s { place_letters f (letters s 0u64 (length s)) 0f32 [] }
val text_width : face ⇒ str ⇒ uint64 = fun f s { f32_to_u64 ((line_of f s).width +ᶠ₃₂ 1f32) }

//// Pixels //////////////////////////////////////////////////////////////////

val mix : char ⇒ uint64 ⇒ uint64 ⇒ char = fun old new a { u8_of_u64 ((u8_to_u64 old * (255u64 - a) + new * a + 127u64) / 255u64) }
// Put [c] on the pixel that begins at the byte [i]. Its last byte is 255 where nothing behind is seen, and the colors are
// multiplied by it. [a] goes from 0, which changes nothing, to 255.
val blend : str ⇒ uint64 ⇒ color ⇒ uint64 ⇒ str = fun t i c a {
  if a =? 0u64 { t } else {
    let t = put t i (mix (at t i) c.blue a); let t = put t (i + 1u64) (mix (at t (i + 1u64)) c.green a);
    let t = put t (i + 2u64) (mix (at t (i + 2u64)) c.red a); put t (i + 3u64) (mix (at t (i + 3u64)) 255u64 a) } }

// The pixels of a line from [x], and the lines from [y]; [f] gives what is put on each one.
type point_color = { color : color ; cover : uint64 }
val rec #loop paint_line : ∀o, sized64⟨o⟩ ⇒ (uint64 ⇒ point_color) ⇒ uint64 ⇒ uint64 ⇒ str ⇒ str = fun k f x i t {
  case k { 0u64 → t | k + 1u64 → let p = f x; paint_line k f (x + 1u64) (i + 4u64) (blend t i p.color p.cover) } }
val rec #loop paint_lines : ∀o, sized64⟨o⟩ ⇒ (uint64 ⇒ uint64 ⇒ point_color) ⇒ box ⇒ uint64 ⇒ uint64 ⇒ str ⇒ str = fun k f b y w t {
  case k { 0u64 → t | k + 1u64 →
    paint_lines k f b (y + 1u64) w (paint_line (sized b.width) (fun x { f x y }) b.left (4u64 * (y * w + b.left)) t) } }
val paint : box ⇒ (uint64 ⇒ uint64 ⇒ point_color) ⇒ picture ⇒ picture = fun b f p {
  let b = common b { left = 0u64, top = 0u64, width = p.width, height = p.height };
  { width = p.width, height = p.height, bytes = paint_lines (sized b.height) f b b.top p.width p.bytes } }

// The pixels of each line have the same color, given by [f].
val rec #loop fill_line : ∀o, sized64⟨o⟩ ⇒ uint8 ⇒ uint8 ⇒ uint8 ⇒ uint64 ⇒ str ⇒ str = fun k r g b i t {
  case k { 0u64 → t | k + 1u64 → fill_line k r g b (i + 4u64) (put (put (put (put t i b) (i + 1u64) g) (i + 2u64) r) (i + 3u64) 255u8) } }
val rec #loop fill_lines : ∀o, sized64⟨o⟩ ⇒ (uint64 ⇒ point_color) ⇒ box ⇒ uint64 ⇒ uint64 ⇒ str ⇒ str = fun k f b y w t {
  case k { 0u64 → t | k + 1u64 →
    let p = f y; let c = p.color; let i = 4u64 * (y * w + b.left); let n = sized b.width;
    fill_lines k f b (y + 1u64) w
      (if p.cover =? 255u64 { fill_line n (u8_of_u64 c.red) (u8_of_u64 c.green) (u8_of_u64 c.blue) i t } else { paint_line n (fun _ { p }) b.left i t }) } }
val paint_same : box ⇒ (uint64 ⇒ point_color) ⇒ picture ⇒ picture = fun b f p {
  let b = common b { left = 0u64, top = 0u64, width = p.width, height = p.height };
  { width = p.width, height = p.height, bytes = fill_lines (sized b.height) f b b.top p.width p.bytes } }

//// Drawings ////////////////////////////////////////////////////////////////

// The color of a plate goes from [high] to [low], its corners are round, and its border has one pixel. The pictures, also the ones of
// the scenes, have one point for each square of [grain] pixels. If the card draws a scene and it is [smooth], each pixel is the mean of
// several points. Nothing is drawn out of [clip]. [Hole] makes a place for a
// scene that is behind: its pixels become 0. [Pointer] draws nothing: it gives the form of the mouse in [clip], unless a later one does.
type plate = { box : box ; high : color ; low : color ; border : color ; round : float32 }
type form = [ Plate of plate ; Text of { left : uint64 ; top : uint64 ; face : face ; text : str ; color : color }
            ; Picture of { box : box ; grain : pos64 ; picture : picture }
            ; Scene of { box : box ; grain : pos64 ; smooth : bool ; scene : scene⟨{}⟩ }
            ; Hole of box ; Pointer of pointer ]
type drawing = { clip : box ; form : form }

// The distance to the border, positive outside.
val outside : box ⇒ float32 ⇒ uint64 ⇒ uint64 ⇒ float32 = fun b r x y {
  let side = fun x left width {
    let half = 0.5f32 *ᶠ₃₂ f32_of_u64 width; f32_abs (f32_of_u64 (x - left) +ᶠ₃₂ 0.5f32 -ᶠ₃₂ half) -ᶠ₃₂ half +ᶠ₃₂ r };
  let u = side x b.left b.width; let v = side y b.top b.height;
  if 0f32 <ᶠ₃₂ u && 0f32 <ᶠ₃₂ v { f32_sqrt (u *ᶠ₃₂ u +ᶠ₃₂ v *ᶠ₃₂ v) -ᶠ₃₂ r } else { (if u <ᶠ₃₂ v { v } else { u }) -ᶠ₃₂ r } }
val level : float32 ⇒ uint64 = fun x { f32_to_u64 (255f32 *ᶠ₃₂ clamp x +ᶠ₃₂ 0.5f32) }
val between_colors : color ⇒ color ⇒ uint64 ⇒ color = fun c d a {
  let f = fun x y { (x * (255u64 - a) + y * a + 127u64) / 255u64 }; { red = f c.red d.red, green = f c.green d.green, blue = f c.blue d.blue } }
val draw_plate : plate ⇒ uint64 ⇒ uint64 ⇒ point_color = fun p x y {
  let d = outside p.box p.round x y; let height = f32_of_u64 p.box.height;
  let c = between_colors p.high p.low (level (f32_of_u64 (y - p.box.top) /ᶠ₃₂ height));
  { color = between_colors c p.border (level (d +ᶠ₃₂ 1.5f32)), cover = level (0.5f32 -ᶠ₃₂ d) } }
// Far enough from both sides, the color does not change along a line.
val paint_plate : box ⇒ plate ⇒ picture ⇒ picture = fun clip q p {
  let b = q.box; let side = f32_to_u64 q.round + 3u64; let f = draw_plate q;
  if b.width ≤ 2u64 * side { paint (common clip b) f p } else {
    let part = fun left width { common clip { left = left, top = b.top, width = width, height = b.height } };
    let p = paint (part b.left side) f p; let p = paint (part (right b - side) side) f p;
    paint_same (part (b.left + side) (b.width - 2u64 * side)) (f (b.left + side)) p } }
val draw_letter : image ⇒ color ⇒ uint64 ⇒ uint64 ⇒ uint64 ⇒ uint64 ⇒ point_color = fun m c left top x y {
  { color = c, cover = u8_to_u64 (at m.cover ((y - top) * m.width + (x - left))) } }
val rec #loop draw_letters : list⟨letter_place⟩ ⇒ box ⇒ color ⇒ uint64 ⇒ uint64 ⇒ picture ⇒ picture = fun l clip c left top p {
  case l {
    []     → p
    k :: l →
      let m = k.image; let x = left + k.x + m.left; let y = top + m.top;
      let b = common clip { left = x, top = y, width = m.width, height = m.height };
      draw_letters l clip c left top (paint b (draw_letter m c x y) p) } }
// A line of [q], whose points are not grouped: most of them hide what is under them, or are not drawn.
val rec #loop copy_line : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ (uint64 ⇒ point_color) ⇒ uint64 ⇒ str ⇒ str = fun k q j f i t {
  case k { 0u64 → t | k + 1u64 →
    let cover = at q (j + 3u64);
    copy_line k q (j + 4u64) f (i + 4u64) (if cover =?₈ 255u8 { put (put (put (put t i (at q j)) (i + 1u64) (at q (j + 1u64))) (i + 2u64) (at q (j + 2u64))) (i + 3u64) cover } else {
      if cover =?₈ 0u8 { t } else { let p = f j; blend t i p.color p.cover } }) } }
val rec #loop copy_lines : ∀o, sized64⟨o⟩ ⇒ picture ⇒ (uint64 ⇒ point_color) ⇒ box ⇒ box ⇒ uint64 ⇒ uint64 ⇒ str ⇒ str = fun k q f from b y w t {
  case k { 0u64 → t | k + 1u64 →
    copy_lines k q f from b (y + 1u64) w (copy_line (sized b.width) q.bytes (4u64 * ((y - from.top) * q.width + b.left - from.left)) f (4u64 * (y * w + b.left)) t) } }
// The last byte of a point of [q] is the part that is drawn, from 0 to 255, and the other ones are already multiplied by it.
val put_picture : box ⇒ box ⇒ pos64 ⇒ picture ⇒ picture ⇒ picture = fun clip b grain q p {
  let point : uint64 ⇒ point_color = fun i {
    let byte = fun k { u8_to_u64 (at q.bytes (i + k)) }; let cover = byte 3u64; let color = fun k {
      if 0u64 < cover && cover < 255u64 { let n = byte k * 255u64 / cover; if n ≤ 255u64 { n } else { 255u64 } } else { byte k } };
    { color = { red = color 2u64, green = color 1u64, blue = color 0u64 }, cover = cover } };
  let c = common clip b;
  if grain =? 1u64 {
    let c = common c { left = 0u64, top = 0u64, width = p.width, height = p.height };
    { width = p.width, height = p.height, bytes = copy_lines (sized c.height) q point b c c.top p.width p.bytes } }
  else { paint c (fun x y { point (4u64 * (((y - b.top) / grain) * q.width + (x - b.left) / grain)) }) p } }
val rec #loop clear_line : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ str ⇒ str = fun k i t { case k { 0u64 → t | k + 1u64 → clear_line k (i + 1u64) (put t i 0u8) } }
val rec #loop clear_lines : ∀o, sized64⟨o⟩ ⇒ box ⇒ uint64 ⇒ uint64 ⇒ str ⇒ str = fun k b y w t {
  case k { 0u64 → t | k + 1u64 → clear_lines k b (y + 1u64) w (clear_line (sized (4u64 * b.width)) (4u64 * (y * w + b.left)) t) } }
val make_hole : box ⇒ picture ⇒ picture = fun b p {
  let b = common b (whole p.width p.height); { width = p.width, height = p.height, bytes = clear_lines (sized b.height) b b.top p.width p.bytes } }
val draw_form : picture ⇒ drawing ⇒ picture = fun p d {
  case d.form {
    Plate[q]    → paint_plate d.clip q p
    Text[t]     → draw_letters (line_of t.face t.text).letters d.clip t.color t.left (t.top + t.face.above) p
    Picture[q]  → put_picture d.clip q.box q.grain q.picture p
    Scene[s]    →
      let b = s.box; let q = draw_points s.grain (fun x y { scene_point black s.scene x y }) b.width b.height;
      put_picture d.clip b s.grain q p
    Hole[b]     → make_hole (common d.clip b) p
    Pointer[_]  → p } }
val blank : uint64 ⇒ uint64 ⇒ picture = fun w h {
  let n = 4u64 * w * h; { width = w, height = h, bytes = array_make 0u64 (if n =? 0u64 { 0u64 } else { n - 1u64 }) 255u8 } }
val draw_all : list⟨drawing⟩ ⇒ uint64 ⇒ uint64 ⇒ picture = fun l w h { fold_left draw_form (blank w h) l }

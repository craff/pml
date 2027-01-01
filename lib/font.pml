// Fonts in the format TrueType: the forms of the letters, and their pixels.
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

//// The tables of the file //////////////////////////////////////////////////

// The numbers have their highest byte first. After the end of the file, they are 0.
val be16 : str ⇒ uint64 ⇒ uint64 = fun t i { 256u64 * u8_to_u64 (at t i) + u8_to_u64 (at t (i + 1u64)) }
val be32 : str ⇒ uint64 ⇒ uint64 = fun t i { 65536u64 * be16 t i + be16 t (i + 2u64) }
val float_of : uint64 ⇒ float32 = fun n { if n < 32768u64 { f32_of_u64 n } else { f32_of_u64 n -ᶠ₃₂ 65536f32 } }
val signed16 : str ⇒ uint64 ⇒ float32 = fun t i { float_of (be16 t i) }

// The place of a table, from its name: 4 bytes, as a number.
val rec find_table : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ uint64 = fun k t name {
  case k {
    0u64     → 0u64
    k + 1u64 → let i = 12u64 + 16u64 * k.int; if be32 t i =? name { be32 t (i + 8u64) } else { find_table k t name } } }

// [metrics] is the number of the widths, and [em] the size of the square where the letters are drawn.
type font = { bytes : str ; forms : uint64 ; places : uint64 ; long : bool ; letters : uint64 ; widths : uint64 ; metrics : uint64
            ; em : float32 ; above : float32 ; below : float32 }
val close open_font : str ⇒ font = fun t {
  let table = fun name { find_table (sized (be16 t 4u64)) t (be32 name 0u64) };
  let head = table "head"; let lines = table "hhea"; let map = table "cmap";
  { bytes = t, forms = table "glyf", places = table "loca", long = 0u64 < be16 t (head + 50u64)
  , letters = map, widths = table "hmtx", metrics = be16 t (lines + 34u64), em = f32_of_u64 (be16 t (head + 18u64))
  , above = signed16 t (lines + 4u64), below = 0f32 -ᶠ₃₂ signed16 t (lines + 6u64) } }

// The number of the form of the letter [c], in a table of segments; 0 if the font does not have it.
val rec find_letter : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ uint64 ⇒ uint64 ⇒ uint64 = fun k t i n c {
  case k {
    0u64     → 0u64
    k + 1u64 →
      let last = i + 14u64 + 2u64 * k.int; let first = last + 2u64 * n + 2u64; let low = be16 t first;
      if low ≤ c && c ≤ be16 t last {
        let delta = be16 t (first + 2u64 * n); let place = first + 4u64 * n; let offset = be16 t place;
        if offset =? 0u64 { (c + delta) % 65536u64 } else {
          let g = be16 t (place + offset + 2u64 * (c - low)); if g =? 0u64 { 0u64 } else { (g + delta) % 65536u64 } }
      } else { find_letter k t i n c } } }
// The first table of this kind.
val rec find_segments : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ uint64 = fun k t map {
  case k {
    0u64     → 0u64
    k + 1u64 → let i = map + be32 t (map + 8u64 + 8u64 * k.int); if be16 t i =? 4u64 { i } else { find_segments k t map } } }
val form_of : font ⇒ uint64 ⇒ uint64 = fun f c {
  let t = f.bytes; let i = find_segments (sized (be16 t (f.letters + 2u64))) t f.letters;
  if i =? 0u64 || 65535u64 < c { 0u64 } else { let n = be16 t (i + 6u64) / 2u64; find_letter (sized n) t i n c } }

// How far the next letter is, for letters of [size] pixels.
val advance : font ⇒ float32 ⇒ uint64 ⇒ float32 = fun f size g {
  let n = if g < f.metrics { g } else { f.metrics - 1u64 }; f32_of_u64 (be16 f.bytes (f.widths + 4u64 * n)) *ᶠ₃₂ size /ᶠ₃₂ f.em }

//// Outlines ////////////////////////////////////////////////////////////////

type point = { x : float32 ; y : float32 }
type edge = { start : point ; end : point }
// A point of a curve, or a control point if [on] is false.
type knot = { on : bool ; at : point }
// The control point that waits for the next point, and the last point of a curve that is being read. With [option], the compiler would not
// see that these points have nothing to do with the other options of the program.
type bend = [ Straight ; Bent of point ]
type last = [ No_knot ; Last of knot ]
// A linear map.
type motion = { xx : float32 ; xy : float32 ; yx : float32 ; yy : float32 ; dx : float32 ; dy : float32 }
val move : motion ⇒ point ⇒ point = fun m p {
  { x = m.xx *ᶠ₃₂ p.x +ᶠ₃₂ m.xy *ᶠ₃₂ p.y +ᶠ₃₂ m.dx, y = m.yx *ᶠ₃₂ p.x +ᶠ₃₂ m.yy *ᶠ₃₂ p.y +ᶠ₃₂ m.dy } }
// First [n], then [m].
val compose : motion ⇒ motion ⇒ motion = fun m n {
  let d = move m { x = n.dx, y = n.dy };
  { xx = m.xx *ᶠ₃₂ n.xx +ᶠ₃₂ m.xy *ᶠ₃₂ n.yx, xy = m.xx *ᶠ₃₂ n.xy +ᶠ₃₂ m.xy *ᶠ₃₂ n.yy
  , yx = m.yx *ᶠ₃₂ n.xx +ᶠ₃₂ m.yy *ᶠ₃₂ n.yx, yy = m.yx *ᶠ₃₂ n.xy +ᶠ₃₂ m.yy *ᶠ₃₂ n.yy, dx = d.x, dy = d.y } }

val middle : point ⇒ point ⇒ point = fun p q { { x = 0.5f32 *ᶠ₃₂ (p.x +ᶠ₃₂ q.x), y = 0.5f32 *ᶠ₃₂ (p.y +ᶠ₃₂ q.y) } }
val line : point ⇒ point ⇒ list⟨edge⟩ ⇒ list⟨edge⟩ = fun p q l { { start = p, end = q } :: l }
// The curve from [p] to [q] with the control point [c], in 8 lines.
val curve : point ⇒ point ⇒ point ⇒ list⟨edge⟩ ⇒ list⟨edge⟩ = fun p c q l {
  let half = fun f p c q l { let a = middle p c; let b = middle c q; let m = middle a b; f p a m (f m b q l) };
  half (half (half (fun p c q l { line p q l }))) p c q l }
val rec outline : list⟨knot⟩ ⇒ point ⇒ bend ⇒ point ⇒ list⟨edge⟩ ⇒ list⟨edge⟩ = fun l p c first r {
  case l {
    []     → case c { Straight → line p first r | Bent[c] → curve p c first r }
    k :: l →
      case c {
        Straight    → if k.on { outline l k.at Straight first (line p k.at r) } else { outline l p Bent[k.at] first r }
        Bent[c] → if k.on { outline l k.at Straight first (curve p c k.at r) } else {
                    let m = middle c k.at; outline l m Bent[k.at] first (curve p c m r) } } } }
// [last] is the last point of the closed curve [l].
val closed : knot ⇒ list⟨knot⟩ ⇒ list⟨edge⟩ ⇒ list⟨edge⟩ = fun last l r {
  case l {
    []     → r
    k :: _ → let first = if last.on { last.at } else { middle last.at k.at }; outline l first Straight first r } }

val end_curve : last ⇒ list⟨knot⟩ ⇒ list⟨edge⟩ ⇒ list⟨edge⟩ = fun last l r { case last { No_knot → r | Last[k] → closed k l r } }

//// The form of a letter ////////////////////////////////////////////////////

val bit : uint64 ⇒ uint64 ⇒ bool = fun n b { u64_shr n b % 2u64 =? 1u64 }
type flags = { list : list⟨uint64⟩ ; next : uint64 }
// The flags of [k] points, from the last one; [again] is the number of times that the last flag is repeated.
val rec #loop read_flags : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ uint64 ⇒ uint64 ⇒ list⟨uint64⟩ ⇒ flags = fun k t i f again l {
  case k {
    0u64     → { list = l, next = i }
    k + 1u64 →
      if 0u64 < again { read_flags k t i f (again - 1u64) (f :: l) } else {
        let f = u8_to_u64 (at t i);
        if bit f 3u64 { read_flags k t (i + 2u64) f (u8_to_u64 (at t (i + 1u64))) (f :: l) } else { read_flags k t (i + 1u64) f 0u64 (f :: l) } } } }
type coordinates = { list : list⟨float32⟩ ; next : uint64 }
// Each coordinate is given from the one before, in 1 or 2 bytes. The bit [b] of the flag says which, and the bit [b + 3] is its sign
// or says that it is the same. The result is from the last point.
val rec #loop read_coordinates : str ⇒ uint64 ⇒ list⟨uint64⟩ ⇒ uint64 ⇒ float32 ⇒ list⟨float32⟩ ⇒ coordinates = fun t b l i x r {
  case l {
    []     → { list = r, next = i }
    f :: l →
      if bit f b {
        let d = f32_of_u64 (u8_to_u64 (at t i)); let x = if bit f (b + 3u64) { x +ᶠ₃₂ d } else { x -ᶠ₃₂ d };
        read_coordinates t b l (i + 1u64) x (x :: r)
      } else {
        if bit f (b + 3u64) { read_coordinates t b l i x (x :: r) } else {
          let x = x +ᶠ₃₂ signed16 t i; read_coordinates t b l (i + 2u64) x (x :: r) } } } }
// The points from the last one. [i] is the number of the next point, [n] the number of the closed curve that we read and [l] its points.
val rec #loop cut : str ⇒ uint64 ⇒ motion ⇒ uint64 ⇒ uint64 ⇒ list⟨uint64⟩ ⇒ list⟨float32⟩ ⇒ list⟨float32⟩ ⇒ last ⇒ list⟨knot⟩ ⇒
    list⟨edge⟩ ⇒ list⟨edge⟩ = fun t ends m n i fs xs ys last l r {
  case fs { [] → end_curve last l r | f :: fs → case xs { [] → end_curve last l r | x :: xs → case ys { [] → end_curve last l r | y :: ys →
    let k : knot = { on = bit f 0u64, at = move m { x = x, y = y } };
    if 0u64 < n && be16 t (ends + 2u64 * (n - 1u64)) =? i {
      cut t ends m (n - 1u64) (i - 1u64) fs xs ys Last[k] (k :: []) (end_curve last l r)
    } else { cut t ends m n (i - 1u64) fs xs ys (case last { No_knot → Last[k] | Last[k] → Last[k] }) (k :: l) r } } } } }
val simple_form : str ⇒ uint64 ⇒ uint64 ⇒ motion ⇒ list⟨edge⟩ ⇒ list⟨edge⟩ = fun t i n m r {
  let ends = i + 10u64; let last = be16 t (ends + 2u64 * (n - 1u64)); let size = be16 t (ends + 2u64 * n);
  let f = read_flags (sized (last + 1u64)) t (ends + 2u64 * n + 2u64 + size) 0u64 0u64 [];
  let l = rev f.list; let x = read_coordinates t 1u64 l f.next 0f32 []; let y = read_coordinates t 2u64 l x.next 0f32 [];
  cut t ends m n last f.list x.list y.list No_knot [] r }

// The place of the form [g], and 0 if nothing is drawn.
val place_of : font ⇒ uint64 ⇒ uint64 = fun f g {
  let read = fun i { if f.long { be32 f.bytes (f.places + 4u64 * i) } else { 2u64 * be16 f.bytes (f.places + 2u64 * i) } };
  let p = read g; if p =? read (g + 1u64) { 0u64 } else { f.forms + p } }
val fraction : str ⇒ uint64 ⇒ float32 = fun t i { signed16 t i /ᶠ₃₂ 16384f32 }
// A form may be made of other ones, such as a letter and its accent.
type part = { form : uint64 ; motion : motion }
val rec parts_of : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ list⟨part⟩ ⇒ list⟨part⟩ = fun k t i r {
  case k {
    0u64     → r
    k + 1u64 →
      let kind = be16 t i; let form = be16 t (i + 2u64); let j = i + 4u64;
      let small = fun i { let n = u8_to_u64 (at t i); if n < 128u64 { f32_of_u64 n } else { f32_of_u64 n -ᶠ₃₂ 256f32 } };
      let wide = bit kind 0u64; let dx = if wide { signed16 t j } else { small j };
      let dy = if wide { signed16 t (j + 2u64) } else { small (j + 1u64) }; let j = if wide { j + 4u64 } else { j + 2u64 };
      // one scale, two, or the four numbers
      let n = if bit kind 3u64 { 1u64 } else { if bit kind 6u64 { 2u64 } else { if bit kind 7u64 { 4u64 } else { 0u64 } } };
      let number = fun i { fraction t (j + 2u64 * i) };
      let xx = if n =? 0u64 { 1f32 } else { number 0u64 };
      let yy = if n ≤ 1u64 { xx } else { number (n - 1u64) };
      let yx = if n =? 4u64 { number 1u64 } else { 0f32 }; let xy = if n =? 4u64 { number 2u64 } else { 0f32 };
      let r = { form = form, motion = { xx = xx, xy = xy, yx = yx, yy = yy, dx = dx, dy = dy } } :: r;
      if bit kind 5u64 { parts_of k t (j + 2u64 * n) r } else { r } } }
// [k] is how many times a part may have parts.
val rec edges : ∀o, sized64⟨o⟩ ⇒ font ⇒ uint64 ⇒ motion ⇒ list⟨edge⟩ ⇒ list⟨edge⟩ = fun k f g m r {
  let t = f.bytes; let i = place_of f g; let n = be16 t i;
  if i =? 0u64 || n =? 0u64 { r } else { if n < 32768u64 { simple_form t i n m r } else {
    case k {
      0u64     → r
      k + 1u64 → fold_left (fun r (p:part) { edges k f p.form (compose m p.motion) r }) r (parts_of (sized 16u64) t (i + 10u64) []) } } } }

//// Pixels //////////////////////////////////////////////////////////////////

type sums = array⟨uint64,float32⟩
val increase : sums ⇒ uint64 ⇒ float32 ⇒ sums = fun t i x { if inside t i { array_update t i (array_get t i +ᶠ₃₂ x) } else { t } }
val rec #loop increase_all : ∀o, sized64⟨o⟩ ⇒ sums ⇒ uint64 ⇒ float32 ⇒ sums = fun k t i x {
  case k { 0u64 → t | k + 1u64 → increase_all k (increase t i x) (i + 1u64) x } }
// The part of an edge in one line of pixels, from [x] to [x'] and with the height [d]: each pixel receives the difference between what is
// covered in it and in the one on its left. [start] is the number of the first pixel of the line.
val cover : sums ⇒ uint64 ⇒ float32 ⇒ float32 ⇒ float32 ⇒ sums = fun t start x x' d {
  let low = if x <ᶠ₃₂ x' { x } else { x' }; let high = if x <ᶠ₃₂ x' { x' } else { x };
  let a = f32_to_u64 low; let b = f32_to_u64 high; let i = start + a; let u = low -ᶠ₃₂ f32_of_u64 a; let v = high -ᶠ₃₂ f32_of_u64 b;
  if b ≤ a { let m = d *ᶠ₃₂ 0.5f32 *ᶠ₃₂ (u +ᶠ₃₂ v); increase (increase t i (d -ᶠ₃₂ m)) (i + 1u64) m } else {
    let s = d /ᶠ₃₂ (high -ᶠ₃₂ low); let first = 0.5f32 *ᶠ₃₂ s *ᶠ₃₂ (1f32 -ᶠ₃₂ u) *ᶠ₃₂ (1f32 -ᶠ₃₂ u); let last = 0.5f32 *ᶠ₃₂ s *ᶠ₃₂ v *ᶠ₃₂ v;
    let n = b - a; let t = increase t i first;
    if n =? 1u64 {
      // the second pixel, then the one after the end
      increase (increase t (i + 1u64) (d -ᶠ₃₂ first -ᶠ₃₂ last)) (i + 2u64) last
    } else {
      let second = s *ᶠ₃₂ (1.5f32 -ᶠ₃₂ u); let t = increase t (i + 1u64) (second -ᶠ₃₂ first); let t = increase_all (sized (n - 2u64)) t (i + 2u64) s;
      increase (increase t (i + n) (d -ᶠ₃₂ second -ᶠ₃₂ f32_of_u64 (n - 2u64) *ᶠ₃₂ s -ᶠ₃₂ last)) (i + n + 1u64) last } } }
val rec #loop cover_lines : ∀o, sized64⟨o⟩ ⇒ sums ⇒ uint64 ⇒ uint64 ⇒ edge ⇒ float32 ⇒ float32 ⇒ float32 ⇒ sums = fun k t width y e x slope sign {
  case k {
    0u64     → t
    k + 1u64 →
      let top = f32_of_u64 y; let bottom = top +ᶠ₃₂ 1f32;
      let from = if top <ᶠ₃₂ e.start.y { e.start.y } else { top }; let to = if e.end.y <ᶠ₃₂ bottom { e.end.y } else { bottom };
      if to ≤ᶠ₃₂ from { t } else {
        let d = to -ᶠ₃₂ from; let x' = x +ᶠ₃₂ slope *ᶠ₃₂ d;
        cover_lines k (cover t (width * y) x x' (sign *ᶠ₃₂ d)) width (y + 1u64) e x' slope sign } } }
// In a wrong file, a point may be out of the image.
val keep_in : uint64 ⇒ uint64 ⇒ point ⇒ point = fun width height p {
  let keep = fun x n { let m = f32_of_u64 n; if 0f32 <ᶠ₃₂ x { if x <ᶠ₃₂ m { x } else { m } } else { 0f32 } };
  { x = keep p.x (width - 2u64), y = keep p.y height } }
val cover_edge : sums ⇒ uint64 ⇒ uint64 ⇒ edge ⇒ sums = fun t width height e {
  let e : edge = { start = keep_in width height e.start, end = keep_in width height e.end };
  let down = e.start.y <ᶠ₃₂ e.end.y; let f : edge = if down { e } else { { start = e.end, end = e.start } };
  let slope = (f.end.x -ᶠ₃₂ f.start.x) /ᶠ₃₂ (f.end.y -ᶠ₃₂ f.start.y);
  cover_lines (sized height) t width (f32_to_u64 f.start.y) f f.start.x slope (if down { 1f32 } else { -1f32 }) }
val rec #loop cover_edges : list⟨edge⟩ ⇒ sums ⇒ uint64 ⇒ uint64 ⇒ sums = fun l t w h {
  case l { [] → t | e :: l → cover_edges l (cover_edge t w h e) w h } }
val rec #loop bytes_of_sums : ∀o, sized64⟨o⟩ ⇒ sums ⇒ uint64 ⇒ float32 ⇒ str ⇒ str = fun k t i x r {
  case k {
    0u64     → r
    k + 1u64 →
      let x = if inside t i { x +ᶠ₃₂ array_get t i } else { x }; let y = f32_abs x; let y = if 1f32 <ᶠ₃₂ y { 1f32 } else { y };
      let r = if inside r i { array_update r i (u8_of_u64 (f32_to_u64 (255f32 *ᶠ₃₂ y +ᶠ₃₂ 0.5f32))) } else { r };
      bytes_of_sums k t (i + 1u64) x r } }

// The pixels of a letter: how much of each one is covered, from 0 to 255. [left] and [top] are the place of the first one from the
// beginning of the letter on its line, modulo 2^64.
type image = { left : uint64 ; top : uint64 ; width : uint64 ; height : uint64 ; cover : str }
val floor : float32 ⇒ int64 = fun x { let n = f32_to_i64 x; if x <ᶠ₃₂ f32_of_i64 n { n -ᵢ₆₄ 1i64 } else { n } }
val image_of : font ⇒ float32 ⇒ uint64 ⇒ image = fun f size g {
  let t = f.bytes; let i = place_of f g;
  if i =? 0u64 { { left = 0u64, top = 0u64, width = 0u64, height = 0u64, cover = "" } } else {
    let s = size /ᶠ₃₂ f.em; let left = floor (s *ᶠ₃₂ signed16 t (i + 2u64)); let right = floor (s *ᶠ₃₂ signed16 t (i + 6u64)) +ᵢ₆₄ 1i64;
    let top = floor (0f32 -ᶠ₃₂ s *ᶠ₃₂ signed16 t (i + 8u64)); let bottom = floor (0f32 -ᶠ₃₂ s *ᶠ₃₂ signed16 t (i + 4u64)) +ᵢ₆₄ 1i64;
    // 2 pixels more, for what comes after the end of a line
    let w = i64_to_u64 (right -ᵢ₆₄ left) + 2u64; let h = i64_to_u64 (bottom -ᵢ₆₄ top);
    // a wrong file could ask for too much memory
    let most = 2u64 + 16u64 * f32_to_u64 size;
    if most < w || most < h || w * h =? 0u64 { { left = 0u64, top = 0u64, width = 0u64, height = 0u64, cover = "" } } else {
    let m : motion = { xx = s, xy = 0f32, yx = 0f32, yy = 0f32 -ᶠ₃₂ s, dx = 0f32 -ᶠ₃₂ f32_of_i64 left, dy = 0f32 -ᶠ₃₂ f32_of_i64 top };
    let n = w * h; let l = edges (sized 4u64) f g m [];
    let sums = cover_edges l (array_make 0u64 (n - 1u64) 0f32) w h;
    { left = i64_to_u64 left, top = i64_to_u64 top, width = w, height = h
    , cover = bytes_of_sums (sized n) sums 0u64 0f32 (array_make 0u64 (n - 1u64) 0u8) } } } }

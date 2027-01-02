// Two objects with a border between them, which is moved with the mouse.
include lib.bool
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.float32
include lib.string
include lib.event
include lib.pointer
include lib.drawing
include lib.control
include lib.scroll

// [part] is the part of the first object, from 1 to 10001, in parts of 10000. It is 0 until the border is moved: then the objects share the place.
type border = { part : uint64 ; held : gripped }
val first_border : border = { part = 0u64, held = { gripped = false } }
val between : uint64 ⇒ uint64 ⇒ uint64 ⇒ uint64 = fun low high n { if n < low { low } else { at_most high n } }
// The size of the first object among [n] pixels: both keep their smallest size, if there is enough place.
val moved_part : uint64 ⇒ uint64 ⇒ glue ⇒ glue ⇒ uint64 = fun part n a b {
  let high = if b.least ≤ n { n - b.least } else { 0u64 }; at_most n (between a.least high (n * (part - 1u64) / 10000u64)) }
val first_size : uint64 ⇒ uint64 ⇒ glue ⇒ glue ⇒ uint64 = fun part n a b { if part =? 0u64 { share n a b } else { moved_part part n a b } }
val first_size_law : ∀part n∈uint64, ∀a b∈glue, first_size part n a b ≤ n = fun part n a b {
  if part =? 0u64 { share_law n a b } else {
    let high = if b.least ≤ n { n - b.least } else { 0u64 }; let wish = n * (part - 1u64) / 10000u64; let k = between a.least high wish; at_most_law n k } }
val split_gap : uint64 = 9u64
val without_gap : uint64 ⇒ uint64 = fun n { if split_gap ≤ n { n - split_gap } else { 0u64 } }
val part_of_place : uint64 ⇒ uint64 ⇒ uint64 ⇒ uint64 = fun n from x {
  if 0u64 < n && from ≤ x { at_most 10000u64 ((x - from) * 10000u64 / n) + 1u64 } else { 1u64 } }

// The place of both objects, and the border.
type cut = { one : box ; two : box ; border : box }
val cut_beside : box ⇒ uint64 ⇒ glue ⇒ glue ⇒ cut = fun b part u v {
  let n = without_gap b.width; let k = first_size part n u v;
  { one = { left = b.left, top = b.top, width = k, height = b.height }, border = { left = b.left + k, top = b.top, width = split_gap, height = b.height }
  , two = { left = b.left + k + split_gap, top = b.top, width = n - k, height = b.height } } }
val cut_above : box ⇒ uint64 ⇒ glue ⇒ glue ⇒ cut = fun b part u v {
  let n = without_gap b.height; let k = first_size part n u v;
  { one = { left = b.left, top = b.top, width = b.width, height = k }, border = { left = b.left, top = b.top + k, width = b.width, height = split_gap }
  , two = { left = b.left, top = b.top + k + split_gap, width = b.width, height = n - k } } }
// A short line in the middle of the border.
val draw_border : theme ⇒ box ⇒ box ⇒ bool ⇒ gripped ⇒ drawing = fun t clip b is_beside g {
  let c = if g.gripped { t.accent } else { t.border };
  let line : box = if is_beside { { left = b.left + 3u64, top = middle_of b.top b.height 40u64, width = 3u64, height = smallest 40u64 b.height } }
    else { { left = middle_of b.left b.width 40u64, top = b.top + 3u64, width = smallest 40u64 b.width, height = 3u64 } };
  drawn clip Plate[{ box = line, high = c, low = c, border = c, round = 1f32 }] }

// What both kinds do: [cut] gives the places, and [part] the one of the border for the mouse.
type split_state⟨s,t⟩ = both⟨border,both⟨s,t⟩⟩
val react_split : ∀s t m, cut ⇒ (place ⇒ uint64) ⇒ control⟨s,m⟩ ⇒ control⟨t,m⟩ ⇒ theme ⇒ event ⇒ split_state⟨s,t⟩ ⇒ answer⟨split_state⟨s,t⟩,m⟩ =
  fun p part c d t e s {
    let g = follow p.border e s.one.held part; let r = join_answers (c.react t p.one e s.two.one) (d.react t p.two e s.two.two);
    let k = case g.messages { [] → s.one.part | n :: _ → n };
    { state = { one = { part = k, held = g.state }, two = r.state }, messages = r.messages, changed = r.changed || g.changed || not (k =? s.one.part) } }
// The first one on the left of the second one.
val split_beside : ∀s t m, control⟨s,m⟩ ⇒ control⟨t,m⟩ ⇒ control⟨split_state⟨s,t⟩,m⟩ = fun c d {
  let both_cut = fun t b (k:border) x y { cut_beside b k.part (c.width t x) (d.width t y) };
  { start = { one = first_border, two = { one = c.start, two = d.start } }, writes = second_writes (both_writes c.writes d.writes)
  , width = fun t s { sum_glue split_gap (c.width t s.two.one) (d.width t s.two.two) }
  , height = fun t s n {
      let n = without_gap n; let k = first_size s.one.part n (c.width t s.two.one) (d.width t s.two.two);
      largest_glue (c.height t s.two.one k) (d.height t s.two.two (n - k)) }
  , draw = fun t b clip s {
      let p = both_cut t b s.one s.two.one s.two.two;
      pointed p.border clip Sideways :: draw_border t clip p.border true s.one.held :: app (c.draw t p.one (common clip p.one) s.two.one) (d.draw t p.two (common clip p.two) s.two.two) }
  , react = fun t (b:box) e s {
      react_split (both_cut t b s.one s.two.one s.two.two) (fun p { part_of_place (without_gap b.width) b.left p.x }) c d t e s } } }
// The first one above the second one.
val split_above : ∀s t m, control⟨s,m⟩ ⇒ control⟨t,m⟩ ⇒ control⟨split_state⟨s,t⟩,m⟩ = fun c d {
  let both_cut = fun t (b:box) (k:border) x y { cut_above b k.part (c.height t x b.width) (d.height t y b.width) };
  { start = { one = first_border, two = { one = c.start, two = d.start } }, writes = second_writes (both_writes c.writes d.writes)
  , width = fun t s { largest_glue (c.width t s.two.one) (d.width t s.two.two) }
  , height = fun t s n { sum_glue split_gap (c.height t s.two.one n) (d.height t s.two.two n) }
  , draw = fun t b clip s {
      let p = both_cut t b s.one s.two.one s.two.two;
      pointed p.border clip Upright :: draw_border t clip p.border false s.one.held :: app (c.draw t p.one (common clip p.one) s.two.one) (d.draw t p.two (common clip p.two) s.two.two) }
  , react = fun t (b:box) e s {
      react_split (both_cut t b s.one s.two.one s.two.two) (fun p { part_of_place (without_gap b.height) b.top p.y }) c d t e s } } }

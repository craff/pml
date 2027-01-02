// Rows of texts, each with a place for it, as in a table or a tree.
include lib.bool
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.float32
include lib.string
include lib.event
include lib.drawing
include lib.control
include lib.scroll

// The text is cut if it is larger than [width]. It is at the right of its place if [ends], as numbers are.
type piece = { left : uint64 ; width : uint64 ; text : str ; ends : bool }
val draw_piece : theme ⇒ box ⇒ box ⇒ piece ⇒ drawing = fun t r clip p {
  let n = text_width t.face p.text + 1u64; let c : box = { left = r.left + p.left, top = r.top, width = p.width, height = r.height };
  text_in t c clip (if p.ends && n < p.width { c.left + p.width - n } else { c.left }) p.text t.ink }
val rec draw_pieces : theme ⇒ box ⇒ box ⇒ list⟨piece⟩ ⇒ list⟨drawing⟩ ⇒ list⟨drawing⟩ = fun t r clip l rest {
  case l { [] → rest | p :: l → draw_piece t r clip p :: draw_pieces t r clip l rest } }
val rec draw_rows_of : theme ⇒ box ⇒ box ⇒ list⟨list⟨piece⟩⟩ ⇒ uint64 ⇒ uint64 ⇒ list⟨drawing⟩ = fun t b clip l i chosen {
  case l { [] → [] | x :: l →
    let r : box = { left = b.left, top = b.top + i * row_of t, width = b.width, height = row_of t }; let rest = draw_rows_of t b clip l (i + 1u64) chosen;
    // the ones that are hidden are not drawn
    if (common clip r).height =? 0u64 { rest } else {
      let l = draw_pieces t r clip x rest;
      if i =? chosen { drawn (common clip r) Plate[{ box = r, high = t.chosen, low = t.chosen, border = t.chosen, round = 3f32 }] :: l } else { l } } } }
val rec right_of : list⟨piece⟩ ⇒ uint64 = fun l { case l { [] → 0u64 | p :: l → largest (p.left + p.width) (right_of l) } }
val rec largest_right : list⟨list⟨piece⟩⟩ ⇒ uint64 = fun l { case l { [] → 0u64 | x :: l → largest (right_of x) (largest_right l) } }

// The number of the row at this place, or [n].
val row_at_place : theme ⇒ box ⇒ uint64 ⇒ place ⇒ uint64 = fun t b n p { let h = row_of t; if 0u64 < h && is_in b p { (p.y - b.top) / h } else { n } }
// One row is chosen. A click sends its number, and the distance from the left. It is usually in [scrollable].
val rows : ∀m, list⟨list⟨piece⟩⟩ ⇒ uint64 ⇒ (uint64 ⇒ uint64 ⇒ m) ⇒ control⟨{},m⟩ = fun l chosen sent {
  let n = count_of l;
  { start = {}, writes = no_writes, width = fun _ _ { { least = 40u64, wish = largest_right l, stretch = 1u64 } }, height = fun t _ _ { rigid (n * row_of t) }
  , draw = fun t b clip _ { draw_rows_of t b clip l 0u64 chosen }
  , react = fun t b e s {
      case e {
        Press[p] → let i = row_at_place t b n p.place;
          if p.button =? 1u64 && i < n { { state = s, messages = sent i (p.place.x - b.left) :: [], changed = false } } else { nothing s }
        Move[_] → nothing s | Release[_] → nothing s | Key[_] → nothing s | Draw → nothing s | Size[_] → nothing s | Close → nothing s | Paste[_] → nothing s | Other → nothing s } } } }
// Only numbers of rows are sent.
val rows_law : ∀m, ∀l∈list⟨list⟨piece⟩⟩, ∀chosen∈uint64, ∀f∈(uint64 ⇒ uint64 ⇒ m), ∀t∈theme, ∀b∈box, ∀p∈mouse, ∀i∈uint64,
  i ≡ row_at_place t b (count_of l) p.place ⇒
  ((rows l chosen f).react t b Press[p] {}).messages ≡ (if p.button =? 1u64 && i < count_of l { f i (p.place.x - b.left) :: [] } else { [] }) =
  fun l chosen f t b p i _ { let n = count_of l; if p.button =? 1u64 && i < n { let x = f i (p.place.x - b.left); qed } else { qed } }

// The object [d] is under [c], and it depends on what [c] remembers.
val above_with : ∀s t m, control⟨s,m⟩ ⇒ (s ⇒ control⟨t,m⟩) ⇒ control⟨both⟨s,t⟩,m⟩ = fun c d {
  let s, t, m such that d : s ⇒ control⟨t,m⟩; let c : control⟨s,m⟩ = c;
  let all : both⟨s,t⟩ ⇒ control⟨both⟨s,t⟩,m⟩ = fun s { above c (d s.one) }; let first = above c (d c.start);
  { start = first.start, writes = first.writes
  , width = fun t s { (all s).width t s }, height = fun t s n { (all s).height t s n }
  , draw = fun t b clip s { (all s).draw t b clip s }, react = fun t b e s { (all s).react t b e s } } }

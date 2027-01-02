// Rows of texts, each with a place for it, as in a table or a tree.
include lib.bool
include lib.option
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
val rec draw_rows_of : theme ⇒ box ⇒ box ⇒ list⟨list⟨piece⟩⟩ ⇒ uint64 ⇒ uint64 ⇒ color ⇒ list⟨drawing⟩ = fun t b clip l i chosen border {
  case l { [] → [] | x :: l →
    let r : box = { left = b.left, top = b.top + i * row_of t, width = b.width, height = row_of t }; let rest = draw_rows_of t b clip l (i + 1u64) chosen border;
    // the ones that are hidden are not drawn
    if (common clip r).height =? 0u64 { rest } else {
      let l = draw_pieces t r clip x rest;
      if i =? chosen { drawn (common clip r) Plate[{ box = r, high = t.chosen, low = t.chosen, border = border, round = 3f32 }] :: l } else { l } } } }
val rec right_of : list⟨piece⟩ ⇒ uint64 = fun l { case l { [] → 0u64 | p :: l → largest (p.left + p.width) (right_of l) } }
val rec largest_right : list⟨list⟨piece⟩⟩ ⇒ uint64 = fun l { case l { [] → 0u64 | x :: l → largest (right_of x) (largest_right l) } }

//// The row that is chosen //////////////////////////////////////////////////

// The number of the row at this place, or [n].
val row_at_place : theme ⇒ box ⇒ uint64 ⇒ place ⇒ uint64 = fun t b n p { let h = row_of t; if 0u64 < h && is_in b p { (p.y - b.top) / h } else { n } }
// The row among [n] that a key chooses after the row [i]. No row was chosen if [n] is not more than [i].
val wished_row : uint64 ⇒ uint64 ⇒ key ⇒ option⟨uint64⟩ = fun n i k {
  let last = n - 1u64;
  let down = fun d { if i < n { at_most last (i + d) } else { 0u64 } }; let up = fun d { if i < n { if d < i { i - d } else { 0u64 } } else { last } };
  if k.command || k.alt { None } else {
    case k.key { Letter[_] → None | Special[s] →
      case s { Up → Some[up 1u64] | Down → Some[down 1u64] | Page_up → Some[up 10u64] | Page_down → Some[down 10u64] | Home → Some[0u64] | End → Some[last] | _ → None } } } }
val only_row : uint64 ⇒ option⟨uint64⟩ ⇒ option⟨uint64⟩ = fun n r { case r { None → None | Some[j] → if j < n { Some[j] } else { None } } }
val row_of_key : uint64 ⇒ uint64 ⇒ key ⇒ option⟨uint64⟩ = fun n i k { only_row n (wished_row n i k) }
val is_row : uint64 ⇒ option⟨uint64⟩ ⇒ bool = fun n r { case r { None → true | Some[j] → j < n } }

// [active] says if the keys are for these rows, and [row] is the last one that was chosen here.
type listing = { active : bool ; row : uint64 }
val rows_writes : writes⟨listing⟩ = {
  selection = fun _ { "" }
  , focus = fun _ enters s {
      let other : listing = { active = not s.active, row = s.row };
      if s.active { { state = other, leaves = true, seen = true } } else { if enters { { state = other, leaves = false, seen = false } } else { { state = s, leaves = false, seen = false } } } } }
// One row is chosen. A click or a key sends its number, and the distance from the left, which is the largest integer for a key. [keys] has the keys first.
val rows : ∀m, list⟨list⟨piece⟩⟩ ⇒ uint64 ⇒ (key ⇒ list⟨m⟩) ⇒ (uint64 ⇒ uint64 ⇒ m) ⇒ control⟨listing,m⟩ = fun l chosen keys sent {
  let n = count_of l;
  { start = { active = false, row = 0u64 }, writes = rows_writes
  , width = fun _ _ { { least = 40u64, wish = largest_right l, stretch = 1u64 } }, height = fun t _ _ { rigid (n * row_of t) }
  , draw = fun t b clip s { draw_rows_of t b clip l 0u64 chosen (if s.active { t.accent } else { t.chosen }) }
  , react = fun t b e s {
      case e {
        Press[p] → let i = row_at_place t b n p.place;
          if p.button =? 1u64 && i < n { { state = { active = true, row = i }, messages = sent i (p.place.x - b.left) :: [], changed = true } }
          else { { state = { active = s.active && is_in b p.place, row = s.row }, messages = [], changed = s.active } }
        Key[k] →
          if s.active {
            case keys k {
              m :: q → { state = { active = true, row = at_most n chosen }, messages = m :: q, changed = false }
              [] → case row_of_key n chosen k { None → nothing s | Some[i] → { state = { active = true, row = i }, messages = sent i 18446744073709551615u64 :: [], changed = true } } } }
          else { nothing s }
        Move[_] → nothing s | Release[_] → nothing s | Draw → nothing s | Size[_] → nothing s | Close → nothing s | Paste[_] → nothing s | Other → nothing s } } } }
val no_keys : ∀m, key ⇒ list⟨m⟩ = fun _ { [] }
// Only numbers of rows are sent, by the mouse and by the keys.
val rows_law : ∀m, ∀l∈list⟨list⟨piece⟩⟩, ∀chosen∈uint64, ∀g∈(key ⇒ list⟨m⟩), ∀f∈(uint64 ⇒ uint64 ⇒ m), ∀t∈theme, ∀b∈box, ∀p∈mouse, ∀s∈listing, ∀i∈uint64,
  i ≡ row_at_place t b (count_of l) p.place ⇒
  ((rows l chosen g f).react t b Press[p] s).messages ≡ (if p.button =? 1u64 && i < count_of l { f i (p.place.x - b.left) :: [] } else { [] }) =
  fun l chosen g f t b p s i _ { let n = count_of l; if p.button =? 1u64 && i < n { let x = f i (p.place.x - b.left); qed } else { let j = is_in b p.place; qed } }
val row_of_key_law : ∀n i∈uint64, ∀k∈key, is_row n (row_of_key n i k) = fun n i k {
  case wished_row n i k { None → qed | Some[j] → if j < n { qed } else { qed } } }

// The rows with a rail: after a key, the row that is chosen is seen.
val seen_row : theme ⇒ listing ⇒ option⟨part_of_height⟩ = fun t s { if s.active { Some[{ top = s.row * row_of t, height = row_of t }] } else { None } }
val scrolled_rows : ∀m, uint64 ⇒ control⟨listing,m⟩ ⇒ control⟨both⟨rail,listing⟩,m⟩ = fun h c { scrollable_to h seen_row c }

// The object depends on the theme.
val with_theme : ∀s m, s ⇒ writes⟨s⟩ ⇒ (theme ⇒ control⟨s,m⟩) ⇒ control⟨s,m⟩ = fun start w c {
  { start = start, writes = w, width = fun t s { (c t).width t s }, height = fun t s n { (c t).height t s n }
  , draw = fun t b clip s { (c t).draw t b clip s }, react = fun t b e s { (c t).react t b e s } } }
val rows_with : ∀m, (theme ⇒ control⟨listing,m⟩) ⇒ control⟨listing,m⟩ = fun c { with_theme { active = false, row = 0u64 } rows_writes c }

// Texts without columns.
val one_piece : theme ⇒ str ⇒ list⟨piece⟩ = fun t s { { left = 6u64, width = text_width t.face s + 1u64, text = s, ends = false } :: [] }
val list_box : ∀m, list⟨str⟩ ⇒ uint64 ⇒ (uint64 ⇒ m) ⇒ control⟨listing,m⟩ = fun l chosen sent {
  let m such that sent : uint64 ⇒ m;
  let rows_for : theme ⇒ control⟨listing,m⟩ = fun t { rows (map (one_piece t) l) chosen no_keys (fun i _ { sent i }) }; rows_with rows_for }

// The object [d] is under [c], and it depends on what [c] remembers.
val above_with : ∀s t m, control⟨s,m⟩ ⇒ (s ⇒ control⟨t,m⟩) ⇒ control⟨both⟨s,t⟩,m⟩ = fun c d {
  let s, t, m such that d : s ⇒ control⟨t,m⟩; let c : control⟨s,m⟩ = c;
  let all : both⟨s,t⟩ ⇒ control⟨both⟨s,t⟩,m⟩ = fun s { above c (d s.one) }; let first = above c (d c.start);
  { start = first.start, writes = first.writes
  , width = fun t s { (all s).width t s }, height = fun t s n { (all s).height t s n }
  , draw = fun t b clip s { (all s).draw t b clip s }, react = fun t b e s { (all s).react t b e s } } }

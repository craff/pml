// A table of texts, whose columns have a title and a width that is changed with the mouse.
include lib.bool
include lib.option
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.float32
include lib.string
include lib.chars
include lib.event
include lib.pointer
include lib.drawing
include lib.control
include lib.scroll
include lib.rows

// [width] is the one of the column until it is changed. [is_number] puts the texts on the right.
type title = { text : str ; width : uint64 ; is_number : bool }
// The order of the rows, which is only shown here: it follows this column, and it goes down if [down].
type sorted_by = { column : uint64 ; down : bool }
// The border on the right of [moved] is moved with the mouse, if there is one. [from] is the left of this column.
type moved = { column : uint64 ; from : uint64 }
type columns = { widths : list⟨uint64⟩ ; moved : option⟨moved⟩ }

//// Widths //////////////////////////////////////////////////////////////////

val rec nth_width : list⟨uint64⟩ ⇒ uint64 ⇒ uint64 = fun l i { case l { [] → 0u64 | w :: l → if i =? 0u64 { w } else { nth_width l (i - 1u64) } } }
val rec with_width : list⟨uint64⟩ ⇒ uint64 ⇒ uint64 ⇒ list⟨uint64⟩ = fun l i n {
  case l { [] → [] | w :: l → if i =? 0u64 { n :: l } else { w :: with_width l (i - 1u64) n } } }
// The other columns keep their width, and none disappears.
val rec other_width : ∀l∈list⟨uint64⟩, ∀i n k∈uint64, ¬ i =? k ⇒ nth_width (with_width l i n) k ≡ nth_width l k = fun l i n k h {
  case l { [] → qed | w :: l →
    if i =? 0u64 { if k =? 0u64 { use eq_equal i 0u64 {}; use eq_equal k 0u64 {}; ✂ } else { qed } } else { if k =? 0u64 { qed } else {
      let a = i - 1u64; let b = k - 1u64; if a =? b { use eq_equal a b {}; use sub_add i 1u64; use sub_add k 1u64; use eq_refl64 i; ✂ } else { use other_width l a n b {}; qed } } } } }
val rec same_count : ∀l∈list⟨uint64⟩, ∀i n∈uint64, count_of (with_width l i n) ≡ count_of l = fun l i n {
  case l { [] → qed | w :: l → if i =? 0u64 { qed } else { use same_count l (i - 1u64) n; qed } } }

// The column whose right border is near [x], and the column at [x]. [left] is the left of the column [i].
val rec border_at : list⟨uint64⟩ ⇒ uint64 ⇒ uint64 ⇒ uint64 ⇒ option⟨moved⟩ = fun l i left x {
  case l { [] → None | w :: l →
    let r = left + w; if r ≤ x + 4u64 && x ≤ r + 4u64 { Some[{ column = i, from = left }] } else { border_at l (i + 1u64) r x } } }
val rec column_at_place : list⟨uint64⟩ ⇒ uint64 ⇒ uint64 ⇒ uint64 ⇒ option⟨uint64⟩ = fun l i left x {
  case l { [] → None | w :: l → if left ≤ x && x < left + w { Some[i] } else { column_at_place l (i + 1u64) (left + w) x } } }

//// Titles //////////////////////////////////////////////////////////////////

// Where the border on the right of a title can be taken.
val border_zone : box ⇒ box = fun b { { left = b.left + b.width - smallest 4u64 b.width, top = b.top, width = 4u64, height = b.height } }
val title_width : title ⇒ uint64 = fun t { t.width }
val total_width : list⟨uint64⟩ ⇒ uint64 = fun l { fold_left (fun n w { n + w }) 0u64 l }
val rec draw_titles : theme ⇒ box ⇒ box ⇒ sorted_by ⇒ list⟨title⟩ ⇒ list⟨uint64⟩ ⇒ uint64 ⇒ uint64 ⇒ list⟨drawing⟩ = fun t b clip o l widths i left {
  case l { [] → [] | x :: l →
    case widths { [] → [] | w :: widths →
      let r : box = { left = left, top = b.top, width = w, height = b.height }; let c = common clip r;
      let text = if i =? o.column { concat (x.text :: (if o.down { " ▼" } else { " ▲" }) :: []) } else { x.text };
      drawn c Plate[{ box = r, high = t.up, low = t.down, border = t.border, round = 2f32 }]
      :: pointed r clip Hand :: pointed (border_zone r) clip Sideways :: draw_piece t r clip { left = 6u64, width = if 12u64 < w { w - 12u64 } else { 0u64 }, text = text, ends = x.is_number }
      :: draw_titles t b clip o l widths (i + 1u64) (left + w) } } }
// A click on a title sends the number of its column.
val title_bar : ∀m, list⟨title⟩ ⇒ sorted_by ⇒ (uint64 ⇒ m) ⇒ control⟨columns,m⟩ = fun l o sent {
  let m such that sent : uint64 ⇒ m;
  { start = { widths = map title_width l, moved = None }, writes = no_writes
  , width = fun _ s { { least = 40u64, wish = total_width s.widths, stretch = 1u64 } }, height = fun t _ _ { rigid (t.face.line + 8u64) }
  , draw = fun t b clip s { draw_titles t b clip o l s.widths 0u64 b.left }
  , react = fun t b e s {
      let stay = fun _ { { state = s, messages = [], changed = false } };
      case e {
        Press[p] →
          if p.button =? 1u64 && is_in b p.place {
            case border_at s.widths 0u64 b.left p.place.x {
              Some[x] → { state = { widths = s.widths, moved = Some[x] }, messages = [], changed = false }
              None → case column_at_place s.widths 0u64 b.left p.place.x { None → stay {} | Some[i] → { state = s, messages = sent i :: [], changed = false } } } }
          else { stay {} }
        Move[p] →
          case s.moved { None → stay {} | Some[x] →
            let n = if x.from + 24u64 ≤ p.x { p.x - x.from } else { 24u64 };
            { state = { widths = with_width s.widths x.column n, moved = s.moved }, messages = [], changed = true } }
        Release[_] → { state = { widths = s.widths, moved = None }, messages = [], changed = false }
        Key[_] → stay {} | Draw → stay {} | Size[_] → stay {} | Close → stay {} | Paste[_] → stay {} | Other → stay {} } } } }

//// The table ///////////////////////////////////////////////////////////////

val rec cells_of : list⟨title⟩ ⇒ list⟨uint64⟩ ⇒ list⟨str⟩ ⇒ uint64 ⇒ list⟨piece⟩ = fun l widths texts left {
  case l { [] → [] | x :: l →
    case widths { [] → [] | w :: widths →
      case texts { [] → [] | s :: texts →
        { left = left + 6u64, width = if 12u64 < w { w - 12u64 } else { 0u64 }, text = s, ends = x.is_number } :: cells_of l widths texts (left + w) } } } }
// [lines] are the texts of each row, and [chosen] is the number of one of them. [h] is the smallest height.
val grid : ∀m, list⟨title⟩ ⇒ list⟨list⟨str⟩⟩ ⇒ uint64 ⇒ sorted_by ⇒ uint64 ⇒ (uint64 ⇒ m) ⇒ (uint64 ⇒ m) ⇒ control⟨both⟨columns,both⟨rail,listing⟩⟩,m⟩ =
  fun titles lines chosen o h choose sort {
    let m such that choose : uint64 ⇒ m;
    let under : columns ⇒ control⟨both⟨rail,listing⟩,m⟩ = fun s {
      let r : control⟨listing,m⟩ = rows (map (fun l { cells_of titles s.widths l 0u64 }) lines) chosen no_keys (fun i _ { choose i }); scrolled_rows h r };
    let all = above_with (title_bar titles o sort) under;
    // the width that is wished is the first one: the object must not move when a border is moved
    { start = all.start, writes = all.writes, width = fun t _ { all.width t all.start }, height = all.height, draw = all.draw, react = all.react } }

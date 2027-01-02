// A text of several lines that the user writes, with colors, for example the ones of a programming language.
include lib.bool
include lib.list
include lib.uint8
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.float32
include lib.string
include lib.chars
include lib.text
include lib.utf8
include lib.event
include lib.edit
include lib.pointer
include lib.drawing
include lib.control
include lib.scroll
include lib.field

//// Lines ///////////////////////////////////////////////////////////////////

// The bytes of a line, without its end, and its number from 0.
type text_line = { from : uint64 ; last : uint64 ; number : uint64 }
// The first byte after the last end of line before [i].
val rec #loop line_start_from : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 = fun k s {
  case k { 0u64 → 0u64 | k + 1u64 → let i = k.int; if at s i =?₈ '\n' { i + 1u64 } else { line_start_from k s } } }
val line_start : str ⇒ uint64 ⇒ uint64 = fun s i { line_start_from (sized i) s }
val line_end : str ⇒ uint64 ⇒ uint64 = fun s i { find s i "\n" }
val rec #loop count_lines_from : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ uint64 = fun k s n {
  case k { 0u64 → n | k + 1u64 → let i = k.int; count_lines_from k s (if at s i =?₈ '\n' { n + 1u64 } else { n }) } }
// The number of ends of line before [i].
val line_number : str ⇒ uint64 ⇒ uint64 = fun s i { count_lines_from (sized i) s 0u64 }
val line_of_place : str ⇒ uint64 ⇒ text_line = fun s i { { from = line_start s i, last = line_end s i, number = line_number s i } }
// The line number [n], or the last one.
val rec #loop skip_lines : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ uint64 = fun k s i {
  case k { 0u64 → i | k + 1u64 → let j = line_end s i; if j < length s { skip_lines k s (j + 1u64) } else { i } } }
val nth_text_line : str ⇒ uint64 ⇒ text_line = fun s n { let i = skip_lines (sized n) s 0u64; { from = i, last = line_end s i, number = n } }

//// Keys ////////////////////////////////////////////////////////////////////

// The place [down] lines lower, or higher, at the same distance from the left: [f] is for the widths.
val place_in_line : face ⇒ str ⇒ text_line ⇒ uint64 ⇒ uint64 = fun f s l x { l.from + place_at f (part_of s l.from l.last) x }
val pixel_in_line : face ⇒ str ⇒ text_line ⇒ uint64 ⇒ uint64 = fun f s l i { text_width f (part_of s l.from i) }
val line_below : face ⇒ str ⇒ uint64 ⇒ uint64 ⇒ uint64 = fun f s i n {
  let l = line_of_place s i; let x = pixel_in_line f s l i; let m = l.number + n; if line_number s (length s) < m { length s } else { place_in_line f s (nth_text_line s m) x } }
val line_above : face ⇒ str ⇒ uint64 ⇒ uint64 ⇒ uint64 = fun f s i n {
  let l = line_of_place s i; let x = pixel_in_line f s l i; if l.number < n { 0u64 } else { place_in_line f s (nth_text_line s (l.number - n)) x } }
// The keys that only move the cursor: where it goes. [page] is the number of lines that are seen.
val moved : face ⇒ uint64 ⇒ str ⇒ uint64 ⇒ special ⇒ bool ⇒ uint64 = fun f page s i k far {
  case k {
    Up        → line_above f s i 1u64
    Down      → line_below f s i 1u64
    Page_up   → line_above f s i page
    Page_down → line_below f s i page
    Home      → if far { 0u64 } else { line_start s i }
    End       → if far { length s } else { line_end s i }
    _         → i } }
val is_move : special ⇒ bool = fun k { case k { Up → true | Down → true | Page_up → true | Page_down → true | Home → true | End → true | _ → false } }
val editor_key : face ⇒ uint64 ⇒ edit ⇒ key ⇒ edit = fun f page e k {
  case k.key {
    Letter[_]  → edit_key e k
    Special[x] →
      if is_move x { let i = moved f page e.text e.cursor.at x k.command; go_to e k.shift i } else {
        case x { Enter → replace e "\n" | _ → edit_key e k } } } }
// These keys never change the text.
val move_law : ∀f∈face, ∀page∈uint64, ∀e∈edit, ∀k∈key, ∀x∈special, k.key ≡ Special[x] ⇒ is_move x ≡ true ⇒ (editor_key f page e k).text ≡ e.text =
  fun f page e k x _ _ { let s = e.text; let c = e.cursor.at; let far = k.command; let i = moved f page s c x far;
    if k.shift { qed } else { qed } }

//// The object //////////////////////////////////////////////////////////////

// The colors are for the bytes of the text, from its beginning, and what is after them has the usual color: so they cannot change what is read.
// A letter of several bytes has the color of the first one.
type span = { size : uint64 ; color : color }
// [top] is the number of the first line that is seen, and [start] the number of pixels that are hidden on the left.
type editing = { cursor : cursor ; active : bool ; held : bool ; top : uint64 ; start : uint64 ; rail : gripped ; past : past }

// The colors of a small language: its comments go to the end of the line.
type syntax = { comment : str ; keywords : list⟨str⟩ }
val is_digit_or_letter : char ⇒ bool = fun c { ('a' ≤₈ c && c ≤₈ 'z') || ('A' ≤₈ c && c ≤₈ 'Z') || ('0' ≤₈ c && c ≤₈ '9') || c =?₈ '_' }
val rec is_among : list⟨str⟩ ⇒ str ⇒ bool = fun l s { case l { [] → false | x :: l → str_equal x s || is_among l s } }
val blue_ink : color = { red = 30u64, green = 80u64, blue = 190u64 }
val green_ink : color = { red = 20u64, green = 130u64, blue = 60u64 }
val orange_ink : color = { red = 180u64, green = 90u64, blue = 10u64 }
val black_ink : color = { red = 30u64, green = 30u64, blue = 35u64 }
// A comment, a word, or one byte. The numbers have a point.
val rec #loop colors_from : ∀o, sized64⟨o⟩ ⇒ syntax ⇒ str ⇒ uint64 ⇒ list⟨span⟩ ⇒ list⟨span⟩ = fun k x s i l {
  case k { 0u64 → rev l | k + 1u64 →
    if length s ≤ i { rev l } else {
      let c = at s i; let is_comment = same_from (sized (length x.comment)) s i x.comment; let is_number = '0' ≤₈ c && c ≤₈ '9';
      let j : uint64 = if is_comment { find s i "\n" } else {
        let j = skip (fun c { is_digit_or_letter c || (is_number && c =?₈ '.') }) s i; if j ≤ i { i + 1u64 } else { j } };
      let color : color = if is_comment { green_ink } else { if is_number { orange_ink } else { if is_among x.keywords (part_of s i j) { blue_ink } else { black_ink } } };
      let l : list⟨span⟩ = { size = j - i, color = color } :: l; colors_from k x s j l } } }
val colors_of : syntax ⇒ str ⇒ list⟨span⟩ = fun x s { colors_from (sized (length s)) x s 0u64 [] }

// The next beginning of a letter.
val rec #loop letter_start : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ uint64 = fun k s i {
  case k { 0u64 → i | k + 1u64 → if i < length s && continues (at s i) { letter_start k s (i + 1u64) } else { i } } }
// The part of a line that is seen from the byte [i], each color in its own text. [b] is the box of the line.
val rec draw_spans : theme ⇒ box ⇒ box ⇒ str ⇒ text_line ⇒ list⟨span⟩ ⇒ uint64 ⇒ list⟨drawing⟩ = fun t b clip s l spans i {
  let piece = fun from last c { text_in { (t : theme) with face = t.mono } b clip (b.left + pixel_in_line t.mono s l from) (part_of s from last) c };
  case spans {
    [] → let from = largest (letter_start (sized 3u64) s i) l.from; if from < l.last { piece from l.last t.ink :: [] } else { [] }
    x :: spans →
      let j = i + x.size; let from = largest (letter_start (sized 3u64) s i) l.from; let last = smallest (letter_start (sized 3u64) s j) l.last; let rest = draw_spans t b clip s l spans j;
      if from < last { piece from last x.color :: rest } else { if l.last ≤ i { [] } else { rest } } } }
// The lines from [l], while there is place. [draw] is for one line.
val rec draw_lines : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ box ⇒ text_line ⇒ (box ⇒ text_line ⇒ list⟨drawing⟩) ⇒ list⟨drawing⟩ = fun k s h b l draw {
  case k { 0u64 → [] | k + 1u64 →
    let r : box = { left = b.left, top = b.top, width = b.width, height = h }; let next = l.last + 1u64;
    let below : box = { left = b.left, top = b.top + h, width = b.width, height = b.height };
    let m : text_line = { from = next, last = line_end s next, number = l.number + 1u64 };
    let rest : list⟨drawing⟩ = if l.last < length s { draw_lines k s h below m draw } else { [] };
    app (draw r l) rest } }
val flat : color ⇒ box ⇒ form = fun c b { Plate[{ box = b, high = c, low = c, border = c, round = 0f32 }] }
val line_height : theme ⇒ uint64 = fun t { t.mono.line + 2u64 }
val seen_lines : theme ⇒ box ⇒ uint64 = fun t b { let h = line_height t; if 0u64 < h { largest 1u64 (b.height / h) } else { 1u64 } }
// The text, without the border and the rail.
val page_box : box ⇒ box = fun b { { left = b.left + 6u64, top = b.top + 4u64, width = b.width - 26u64, height = b.height - 8u64 } }
val rail_place : box ⇒ box = fun b { { left = b.left + b.width - 14u64, top = b.top + 4u64, width = 10u64, height = b.height - 8u64 } }
// The greatest number of the first line, when the last one is [last].
val highest : uint64 ⇒ uint64 ⇒ uint64 = fun page last { if last < page { 0u64 } else { last + 1u64 - page } }
// The first line only changes if the line [n] is not seen.
val see_line : uint64 ⇒ uint64 ⇒ uint64 ⇒ uint64 = fun top page n { if n < top { n } else { if top + page ≤ n { n + 1u64 - page } else { top } } }

// The selection behind a line, and the cursor in front of it. [a] and [z] are the ends of the selection.
val draw_selection : theme ⇒ box ⇒ box ⇒ str ⇒ text_line ⇒ uint64 ⇒ uint64 ⇒ list⟨drawing⟩ = fun t r in s l a z {
  let u = largest a l.from; let v = smallest z l.last;
  if u < v {
    let left = r.left + pixel_in_line t.mono s l u; let right = r.left + pixel_in_line t.mono s l v;
    drawn in (flat t.chosen { left = left, top = r.top, width = right - left, height = r.height }) :: [] } else { [] } }
val draw_cursor : theme ⇒ box ⇒ box ⇒ str ⇒ text_line ⇒ uint64 ⇒ bool ⇒ list⟨drawing⟩ = fun t r in s l at active {
  if active && l.from ≤ at && at ≤ l.last {
    drawn in (flat t.ink { left = r.left + pixel_in_line t.mono s l at, top = r.top + 1u64, width = 1u64, height = r.height - 2u64 }) :: [] } else { [] } }
// [i] is the place of the lines.
val draw_page : theme ⇒ box ⇒ box ⇒ str ⇒ list⟨span⟩ ⇒ editing ⇒ list⟨drawing⟩ = fun t i in s spans x {
  let c = keep_cursor s x.cursor; let a = before c; let z = after c; let at = c.at; let active = x.active; let n = seen_lines t i + 1u64;
  let moved_left : box = { left = i.left - x.start, top = i.top, width = i.width, height = i.height };
  let draw : box ⇒ text_line ⇒ list⟨drawing⟩ = fun r l {
    app (draw_selection t r in s l a z) (app (draw_spans t r in s l spans 0u64) (draw_cursor t r in s l at active)) };
  draw_lines (sized n) s (line_height t) moved_left (nth_text_line s (at_most (highest (seen_lines t i) (line_number s (length s))) x.top)) draw }
// The place of the lines that are seen, among [last] + 1 lines, if some are hidden.
val knob_of_page : theme ⇒ box ⇒ box ⇒ uint64 ⇒ uint64 ⇒ gripped ⇒ list⟨drawing⟩ = fun t b clip last top g {
  let r = rail_place b; let page = seen_lines t (page_box b); let most = highest page last; let all = most + page;
  if 0u64 < most && 0u64 < all {
    let size = largest 20u64 (r.height * page / all); let free = if size < r.height { r.height - size } else { 0u64 };
    let y = at_most most top * free / most; let c = if g.gripped { t.accent } else { t.border };
    drawn clip Plate[{ box = { left = r.left, top = r.top + y, width = r.width, height = size }, high = c, low = c, border = c, round = 5f32 }] :: []
  } else { [] } }

val editor_writes : str ⇒ writes⟨editing⟩ = fun s {
  { selection = fun x { selected_text s x.cursor x.active }
  , focus = fun _ enters x {
      let with_active = fun (active:bool) { { cursor = x.cursor, active = active, held = false, top = x.top, start = x.start, rail = x.rail, past = x.past } };
      if x.active { { state = with_active false, leaves = true, seen = true } } else {
      if enters { { state = with_active true, leaves = false, seen = false } } else { { state = x, leaves = false, seen = false } } } } } }

// The text is the one of the document: [send] gives the message for each new one. [colors] gives the colors of a text, and [lines] is the smallest
// number of lines.
val editor : ∀m, uint64 ⇒ (str ⇒ list⟨span⟩) ⇒ str ⇒ (str ⇒ m) ⇒ control⟨editing,m⟩ = fun lines colors s send {
  let last = line_number s (length s);
  { start = { cursor = { at = 0u64, mark = 0u64 }, active = false, held = false, top = 0u64, start = 0u64, rail = { gripped = false }, past = no_past }, writes = editor_writes s
  , width = fun t _ { let n = text_width t.mono "n"; { least = 10u64 * n + 26u64, wish = 60u64 * n + 26u64, stretch = 1u64 } }
  , height = fun t _ _ { let n = lines * line_height t + 8u64; { least = n, wish = n, stretch = 1u64 } }
  , draw = fun t b clip x {
      drawn clip Plate[{ box = b, high = t.paper, low = t.paper, border = if x.active { t.accent } else { t.border }, round = 4f32 }]
      :: pointed (page_box b) clip Beam :: app (knob_of_page t b clip last x.top x.rail) (draw_page t (page_box b) (common clip (page_box b)) s (colors s) x) }
  , react = fun t b e x {
      let i = page_box b; let c = keep_cursor s x.cursor; let page = seen_lines t i; let h = line_height t; let most = highest page last; let top = at_most most x.top;
      // after a change, the cursor is seen
      let go = fun (c:cursor) active held u l past {
        let p = line_of_place u c.at; let y = see_line top page p.number; let n = see_cursor t.mono (part_of u p.from p.last) (c.at - p.from) i.width x.start;
        { state = { cursor = c, active = active, held = held, top = y, start = n, rail = x.rail, past = past }, messages = l
        , changed = not (same_cursor c x.cursor && same_bool active x.active && y =? x.top && n =? x.start) } };
      let point = fun (p:place) {
        let y = if i.top ≤ₛ p.y && 0u64 < h { top + (p.y - i.top) / h } else { if 0u64 < top { top - 1u64 } else { 0u64 } };
        let l = nth_text_line s (at_most last y); if i.left ≤ₛ p.x { place_in_line t.mono s l (p.x - i.left + x.start) } else { l.from } };
      let view = fun top rail { { state = { cursor = x.cursor, active = x.active, held = x.held, top = top, start = x.start, rail = rail, past = x.past }, messages = [], changed = true } };
      let g = follow (rail_place b) e x.rail (fun p { value_on most (rail_place b).top (rail_place b).height p.y });
      if g.changed || x.rail.gripped { view (case g.messages { [] → top | n :: _ → n }) g.state } else {
        case e {
          Press[p]   →
            if not (is_in b p.place) { go c false false s [] x.past } else {
            if p.button =? 1u64 { let k = point p.place; go { at = k, mark = k } true true s [] x.past } else {
            if p.button =? 4u64 { view (if 3u64 < top { top - 3u64 } else { 0u64 }) x.rail } else {
            if p.button =? 5u64 { view (at_most most (top + 3u64)) x.rail } else { nothing x } } } }
          Move[p]    → if x.held { go { at = point p, mark = c.mark } true true s [] x.past } else { nothing x }
          Release[_] → if x.held { go c x.active false s [] x.past } else { nothing x }
          Key[k]     →
            if x.active {
              let q = history_key (editor_key t.mono page) x.past { text = s, cursor = c } k; let r = q.edit;
              go r.cursor true x.held r.text (if str_equal r.text s { [] } else { send r.text :: [] }) q.past
            } else { nothing x }
          Paste[p]   →
            if x.active {
              let q = paste (fun s { without_returns s }) x.past { text = s, cursor = c } p; let r = q.edit;
              go r.cursor true x.held r.text (if str_equal r.text s { [] } else { send r.text :: [] }) q.past
            } else { nothing x }
          Draw → nothing x | Size[_] → nothing x | Close → nothing x | Other → nothing x } } } } }

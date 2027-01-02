// A line of text that the user writes. The text is the one of the document: what is shown is never something else.
include lib.bool
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.float32
include lib.string
include lib.chars
include lib.font
include lib.utf8
include lib.text
include lib.event
include lib.edit
include lib.pointer
include lib.drawing
include lib.control

// [active] says if the keys are for this field, [held] if the mouse is selecting, [start] is the first pixel of the text that is seen,
// and [past] is for undo.
type writing = { cursor : cursor ; active : bool ; held : bool ; start : uint64 ; past : past }
val width_before : face ⇒ str ⇒ uint64 ⇒ uint64 = fun f s i { if i =? 0u64 { 0u64 } else { text_width f (part_of s 0u64 i) } }
// The place in the text of the pixel [x]: the nearest one between two letters.
val rec #loop place_from : face ⇒ list⟨uint64⟩ ⇒ float32 ⇒ float32 ⇒ uint64 ⇒ uint64 = fun f l x w i {
  case l {
    []     → i
    c :: l →
      let a = advance f.font f.size (form_of f.font c);
      if x <ᶠ₃₂ w +ᶠ₃₂ 0.5f32 *ᶠ₃₂ a { i } else { let n = length (utf8_of c); place_from f l x (w +ᶠ₃₂ a) (i + n) } } }
val place_at : face ⇒ str ⇒ uint64 ⇒ uint64 = fun f s x { place_from f (letters s 0u64 (length s)) (f32_of_u64 x) 0f32 0u64 }

val inner_box : box ⇒ box = fun b { { left = b.left + 6u64, top = b.top + 2u64, width = if 12u64 < b.width { b.width - 12u64 } else { 0u64 }, height = b.height - 4u64 } }
// The beginning changes only if the cursor is not seen.
val see_cursor : face ⇒ str ⇒ uint64 ⇒ uint64 ⇒ uint64 ⇒ uint64 = fun f s i width start {
  let x = width_before f s i; if x < start { x } else { if start + width < x + 1u64 { x + 1u64 - width } else { start } } }

// What a text says for the clipboard and for Tab. When the keys come, all the text is selected.
val selected_text : str ⇒ cursor ⇒ bool ⇒ str = fun s c active { let c = keep_cursor s c; if active { part_of s (before c) (after c) } else { "" } }
val field_writes : str ⇒ writes⟨writing⟩ = fun s {
  { selection = fun x { selected_text s x.cursor x.active }
  , focus = fun _ enters x {
      let with_active = fun (c:cursor) (active:bool) { { cursor = c, active = active, held = false, start = x.start, past = x.past } };
      if x.active { { state = with_active x.cursor false, leaves = true, seen = true } } else {
      if enters { { state = with_active { at = length s, mark = 0u64 } true, leaves = false, seen = false } } else { { state = x, leaves = false, seen = false } } } } } }
val same_cursor : cursor ⇒ cursor ⇒ bool = fun a b { a.at =? b.at && a.mark =? b.mark }
// [wish] is the number of letters that are seen, if there is enough place. [send] gives the message for each new text.
val field : ∀m, uint64 ⇒ str ⇒ (str ⇒ m) ⇒ control⟨writing,m⟩ = fun wish s send {
  { start = { cursor = { at = 0u64, mark = 0u64 }, active = false, held = false, start = 0u64, past = no_past }, writes = field_writes s
  , width = fun t _ { let n = wish * text_width t.face "n"; { least = 40u64, wish = n + 12u64, stretch = 1u64 } }
  , height = fun t _ _ { rigid (t.face.line + 12u64) }
  , draw = fun t b clip x {
      let i = inner_box b; let c = keep_cursor s x.cursor; let in = common clip i;
      // the size of the box may have changed since the last key
      let start = if x.active { see_cursor t.face s c.at i.width x.start } else { x.start };
      let place = fun k { i.left + width_before t.face s k - start };
      let a = place (before c); let bar : box = { left = place c.at, top = i.top + 2u64, width = 1u64, height = i.height - 4u64 };
      let chosen : box = { left = a, top = i.top + 2u64, width = place (after c) - a, height = i.height - 4u64 };
      let l : list⟨drawing⟩ = text_in t i clip (i.left - start) s t.ink :: [];
      let l : list⟨drawing⟩ = if x.active { l @ (drawn in Plate[{ box = bar, high = t.ink, low = t.ink, border = t.ink, round = 0f32 }] :: []) } else { l };
      let l : list⟨drawing⟩ = if no_selection c { l } else {
        drawn in Plate[{ box = chosen, high = t.chosen, low = t.chosen, border = t.chosen, round = 0f32 }] :: l };
      drawn clip Plate[{ box = b, high = t.paper, low = t.paper, border = if x.active { t.accent } else { t.border }, round = 4f32 }] :: pointed b clip Beam :: l }
  , react = fun t b e x {
      let i = inner_box b; let c = keep_cursor s x.cursor;
      let go = fun (c:cursor) active held s l past {
        let y = see_cursor t.face s c.at i.width x.start;
        { state = { cursor = c, active = active, held = held, start = y, past = past }, messages = l
        , changed = not (same_cursor c x.cursor && same_bool active x.active && y =? x.start) } };
      let point = fun (p:place) { if i.left ≤ₛ p.x { place_at t.face s (p.x - i.left + x.start) } else { 0u64 } };
      case e {
        Press[p]   → if p.button =? 1u64 && is_in b p.place { let k = point p.place; go { at = k, mark = k } true true s [] x.past } else { go c false false s [] x.past }
        Move[p]    → if x.held { go { at = point p, mark = c.mark } true true s [] x.past } else { nothing x }
        Release[_] → if x.held { go c x.active false s [] x.past } else { nothing x }
        Key[k]     →
          if x.active {
            let q = history_key edit_key x.past { text = s, cursor = c } k; let r = q.edit;
            go r.cursor true x.held r.text (if str_equal r.text s { [] } else { send r.text :: [] }) q.past
          } else { nothing x }
        Paste[p]   →
          if x.active {
            let q = paste (fun s { if length s =? 0u64 { s } else { one_line s } }) x.past { text = s, cursor = c } p; let r = q.edit;
            go r.cursor true x.held r.text (if str_equal r.text s { [] } else { send r.text :: [] }) q.past
          } else { nothing x }
        Draw → nothing x | Size[_] → nothing x | Close → nothing x | Other → nothing x } } } }

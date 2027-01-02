// A text that is being written, with a cursor and a selection.
include lib.bool
include lib.list
include lib.uint8
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.string
include lib.chars
include lib.array
include lib.utf8
include lib.text
include lib.unicode
include lib.event

// The cursor is before the byte number [at], and the selection goes from there to [mark].
type cursor = { at : uint64 ; mark : uint64 }
type edit = { text : str ; cursor : cursor }
val before : cursor ⇒ uint64 = fun c { if c.at ≤ c.mark { c.at } else { c.mark } }
val after : cursor ⇒ uint64 = fun c { if c.at ≤ c.mark { c.mark } else { c.at } }
val no_selection : cursor ⇒ bool = fun c { c.at =? c.mark }
// The text may have changed since the cursor was put.
val keep_cursor : str ⇒ cursor ⇒ cursor = fun s c {
  let n = length s; { at = if c.at ≤ n { c.at } else { n }, mark = if c.mark ≤ n { c.mark } else { n } } }

val replace : edit ⇒ str ⇒ edit = fun e s {
  let a = before e.cursor; let t = e.text; let i = a + length s;
  { text = concat (part_of t 0u64 a :: s :: part_of t (after e.cursor) (length t) :: []), cursor = { at = i, mark = i } } }
// The selection goes to the new place of the cursor if [far], and it is empty otherwise.
val go_to : edit ⇒ bool ⇒ uint64 ⇒ edit = fun e far i { { text = e.text, cursor = { at = i, mark = if far { e.cursor.mark } else { i } } } }

// The beginning of the word before [i], and the end of the word after.
val rec #loop word_before : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ bool ⇒ uint64 = fun k s i seen {
  case k {
    0u64     → i
    k + 1u64 →
      let j = previous s i; let w = in_word (letter_at s j).code;
      if i =? 0u64 || (seen && not w) { i } else { word_before k s j w } } }
val rec #loop word_after : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ bool ⇒ uint64 = fun k s i seen {
  case k {
    0u64     → i
    k + 1u64 →
      let w = in_word (letter_at s i).code; if length s ≤ i || (seen && not w) { i } else { word_after k s (following s i) w } } }

// What a key does in a line of text. The other keys do nothing.
val edit_key : edit ⇒ key ⇒ edit = fun e k {
  let t = e.text; let c = e.cursor; let n = length t; let empty = no_selection c; let steps = fun _ { sized n };
  case k.key {
    Letter[x] →
      if k.command { if x =? 97u64 { { text = t, cursor = { at = n, mark = 0u64 } } } else { e } } else { replace e (utf8_of x) }
    Special[s] →
      let left = fun _ { if k.command { word_before (steps {}) t c.at false } else { previous t c.at } };
      let right = fun _ { if k.command { word_after (steps {}) t c.at false } else { following t c.at } };
      case s {
        Left      → if empty || k.shift { go_to e k.shift (left {}) } else { go_to e false (before c) }
        Right     → if empty || k.shift { go_to e k.shift (right {}) } else { go_to e false (after c) }
        Home      → go_to e k.shift 0u64
        End       → go_to e k.shift n
        Backspace → if empty { replace (go_to e true (left {})) "" } else { replace e "" }
        Delete    → if empty { replace (go_to e true (right {})) "" } else { replace e "" }
        Up → e | Down → e | Page_up → e | Page_down → e | Enter → e | Tab → e | Insert → e | Escape → e | Function[_] → e } } }

//// Undo ////////////////////////////////////////////////////////////////////

// The texts before and after [text], the nearest one first. [joins] says if the next letter is for the same step.
type past = { before : list⟨edit⟩ ; after : list⟨edit⟩ ; text : str ; joins : bool }
val no_past : past = { before = [], after = [], text = "", joins = false }
// The text [e] becomes [f]. The letters of a word are one step. If the program has changed the text since the last key, the past is forgotten.
val remember : past ⇒ edit ⇒ edit ⇒ bool ⇒ past = fun p e f joins {
  let known = str_equal p.text e.text; let same = joins && p.joins && known;
  let before : list⟨edit⟩ = if same { p.before } else { if known { e :: p.before } else { e :: [] } };
  { before = before, after = [], text = f.text, joins = joins } }
type changed = { past : past ; edit : edit }
val undo : past ⇒ edit ⇒ changed = fun p e {
  if str_equal p.text e.text { case p.before { [] → { past = p, edit = e } | x :: l → { past = { before = l, after = e :: p.after, text = x.text, joins = false }, edit = x } } }
  else { { past = p, edit = e } } }
val redo : past ⇒ edit ⇒ changed = fun p e {
  if str_equal p.text e.text { case p.after { [] → { past = p, edit = e } | x :: l → { past = { before = e :: p.before, after = l, text = x.text, joins = false }, edit = x } } }
  else { { past = p, edit = e } } }
// A step that does not join the one before can be undone: the text and the cursor come back.
val undo_law : ∀p∈past, ∀e f∈edit, str_equal f.text f.text ⇒ (undo (remember p e f false) f).edit ≡ e = fun p e f _ {
  let known = str_equal p.text e.text; if known { qed } else { qed } }
// Then the other one comes back too.
val redo_law : ∀p∈past, ∀e f∈edit, str_equal f.text f.text ⇒ str_equal e.text e.text ⇒
    (let u = undo (remember p e f false) f; (redo u.past u.edit).edit) ≡ f = fun p e f _ _ {
  let known = str_equal p.text e.text; if known { qed } else { qed } }

// What the keys do to a text with its past. [key] is for the other ones.
val history_key : (edit ⇒ key ⇒ edit) ⇒ past ⇒ edit ⇒ key ⇒ changed = fun key p e k {
  let letter = case k.key { Letter[x] → small x | Special[_] → 0u64 };
  if k.command && letter =? 122u64 { if k.shift { redo p e } else { undo p e } } else {
  if k.command && letter =? 121u64 { redo p e } else {
    let f = key e k; let joins = not k.command && no_selection e.cursor && in_word letter;
    let q : past = if str_equal f.text e.text { { before = p.before, after = p.after, text = p.text, joins = false } } else { remember p e f joins }; { past = q, edit = f } } } }
// A line has no end of line, and a text has no "\r" before them.
val one_line : str ⇒ str = fun s { array_init 0u64 (if length s =? 0u64 { 0u64 } else { length s - 1u64 }) (fun i { let c = at s i; if c <₈ 32u8 { ' ' } else { c } }) }
val rec without_from : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ list⟨str⟩ = fun k s i {
  case k { 0u64 → [] | k + 1u64 →
    let n = length s; if n ≤ i { [] } else { let j = find s i "\r"; part_of s i j :: without_from k s (j + 1u64) } } }
val without_returns : str ⇒ str = fun s { concat (without_from (sized (length s)) s 0u64) }
// The text of the clipboard instead of the selection. [clean] is for the bytes that the text cannot have.
val paste : (str ⇒ str) ⇒ past ⇒ edit ⇒ str ⇒ changed = fun clean p e s {
  let f = replace e (clean s); { past = if str_equal f.text e.text { p } else { remember p e f false }, edit = f } }

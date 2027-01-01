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

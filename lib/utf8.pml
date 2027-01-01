// Texts in UTF-8: the letters are numbers of Unicode, and the positions are the ones of the bytes.
include lib.bool
include lib.list
include lib.uint8
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.array
include lib.string
include lib.chars

// A byte that continues a letter. The other ones begin one.
val continues : char ⇒ bool = fun c { 128u8 ≤₈ c && c <₈ 192u8 }
val letter_size : char ⇒ uint64 = fun c {
  if c <₈ 192u8 { 1u64 } else { if c <₈ 224u8 { 2u64 } else { if c <₈ 240u8 { 3u64 } else { 4u64 } } } }

type letter = { code : uint64 ; size : uint64 }
// The letter at [i]. A byte that is not correct is the letter 65533.
val letter_at : str ⇒ uint64 ⇒ letter = fun s i {
  let c = at s i; let n = letter_size c; let x = u8_to_u64 c;
  let more = fun k { let d = at s (i + k); if continues d { u8_to_u64 d - 128u64 } else { 4194304u64 } };
  let code =
    if n =? 1u64 { if continues c { 65533u64 } else { x } } else {
    if n =? 2u64 { 64u64 * (x - 192u64) + more 1u64 } else {
    if n =? 3u64 { 4096u64 * (x - 224u64) + 64u64 * more 1u64 + more 2u64 } else {
      262144u64 * (x - 240u64) + 4096u64 * more 1u64 + 64u64 * more 2u64 + more 3u64 } } };
  if code < 1114112u64 { { code = code, size = n } } else { { code = 65533u64, size = 1u64 } } }

val rec #loop letters_from : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ uint64 ⇒ list⟨uint64⟩ ⇒ list⟨uint64⟩ = fun k s i last l {
  case k {
    0u64     → l
    k + 1u64 → if last ≤ i { l } else { let c = letter_at s i; let l : list⟨uint64⟩ = c.code :: l; letters_from k s (i + c.size) last l } } }
// The letters from [i] to the one before [last].
val letters : str ⇒ uint64 ⇒ uint64 ⇒ list⟨uint64⟩ = fun s i last { rev (letters_from (sized (length s)) s i last []) }

// Where the letter before the position [i] begins, and where the one at [i] ends.
val rec before_letter : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 = fun k s {
  case k { 0u64 → 0u64 | k + 1u64 → if continues (at s k.int) { before_letter k s } else { k.int } } }
val previous : str ⇒ uint64 ⇒ uint64 = fun s i { before_letter (sized i) s }
val following : str ⇒ uint64 ⇒ uint64 = fun s i { let n = length s; let j = i + (letter_at s i).size; if j < n { j } else { n } }

// The bytes of a letter.
val utf8_of : uint64 ⇒ str = fun c {
  let first = fun n { of_char (u8_of_u64 n) }; let more = fun k { of_char (u8_of_u64 (128u64 + u64_shr c (6u64 * k) % 64u64)) };
  if c < 128u64 { first c } else {
  if c < 2048u64 { concat (first (192u64 + c / 64u64) :: more 0u64 :: []) } else {
  if c < 65536u64 { concat (first (224u64 + c / 4096u64) :: more 1u64 :: more 0u64 :: []) } else {
    concat (first (240u64 + c / 262144u64) :: more 2u64 :: more 1u64 :: more 0u64 :: []) } } } }

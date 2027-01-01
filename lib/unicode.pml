// The categories of the letters of Unicode, their capital and small letters, and the letters that are made of two other ones.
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
include lib.text
include lib.unicode_data

val code_in : str ⇒ uint64 ⇒ uint64 = fun t i {
  65536u64 * u8_to_u64 (at t i) + 256u64 * u8_to_u64 (at t (i + 1u64)) + u8_to_u64 (at t (i + 2u64)) }
// The place of the last record that begins with [c] or a smaller code, among [n] records of [size] bytes from the number [low]: [k]
// bounds the number of steps.
val rec #loop last_record : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ uint64 ⇒ uint64 ⇒ uint64 ⇒ uint64 = fun k t size c low n {
  case k {
    0u64     → low * size
    k + 1u64 →
      if n ≤ 1u64 { low * size } else {
        let half = n / 2u64; let m = low + half;
        if code_in t (m * size) ≤ c { last_record k t size c m (n - half) } else { last_record k t size c low half } } } }

// Two letters, such as "Lu" for the capital letters.
val category : uint64 ⇒ str = fun c {
  let t = category_table; let i = last_record (sized 20u64) t 5u64 c 0u64 (length t / 5u64); part_of t (i + 3u64) (i + 5u64) }
val is_sort : uint64 ⇒ char ⇒ bool = fun c a { at (category c) 0u64 =?₈ a }
val is_letter : uint64 ⇒ bool = fun c { is_sort c 'L' }
// Letters, accents and digits.
val in_word : uint64 ⇒ bool = fun c { is_sort c 'L' || is_sort c 'M' || is_sort c 'N' || c =? 95u64 }

// The other case of a letter, or 0. The letters with a third form, such as "ǅ", have two records: the capital letter is in the first one.
val other_case : bool ⇒ uint64 ⇒ uint64 = fun first c {
  let t = case_table; let i = last_record (sized 20u64) t 6u64 c 0u64 (length t / 6u64);
  let i = if first && 6u64 ≤ i && code_in t (i - 6u64) =? c { i - 6u64 } else { i };
  if code_in t i =? c { code_in t (i + 3u64) } else { 0u64 } }
val capital : uint64 ⇒ uint64 = fun c {
  let d = other_case true c; if d =? 0u64 || str_equal (category c) "Lu" { c } else { d } }
val small : uint64 ⇒ uint64 = fun c {
  let d = other_case false c; if d =? 0u64 || str_equal (category c) "Ll" { c } else { d } }

val rec #loop find_pair : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ uint64 ⇒ uint64 ⇒ uint64 = fun k i a b {
  case k {
    0u64     → 0u64
    k + 1u64 →
      let t = pair_table; if code_in t (i + 3u64) =? a && code_in t (i + 6u64) =? b { code_in t i } else { find_pair k (i + 9u64) a b } } }
// The letter [a] with the accent [b], which is a code from 768, or 0.
val compose : uint64 ⇒ uint64 ⇒ uint64 = fun a b { find_pair (sized (length pair_table / 9u64)) 0u64 a b }

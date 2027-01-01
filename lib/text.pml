// Searching and reading in a text, from a position. After the end, there are zeros.
include lib.bool
include lib.uint8
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.array
include lib.string
include lib.chars

val rec same_from : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ str ⇒ bool = fun k t i p {
  case k { 0u64 → true | k + 1u64 → if at t (i + k.int) =?₈ at p k.int { same_from k t i p } else { false } } }
val rec #loop find_from : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ str ⇒ uint64 = fun k t i p {
  case k { 0u64 → length t | k + 1u64 → if same_from (sized (length p)) t i p { i } else { find_from k t (i + 1u64) p } } }
// The place of the first [p] in [t] from [i], or the length of [t].
val find : str ⇒ uint64 ⇒ str ⇒ uint64 = fun t i p { let n = length t; if i ≤ n { find_from (sized (n - i)) t i p } else { n } }
// The end of the characters of this sort from [i].
val rec #loop skip_from : ∀o, sized64⟨o⟩ ⇒ (char ⇒ bool) ⇒ str ⇒ uint64 ⇒ uint64 = fun k f t i {
  case k { 0u64 → i | k + 1u64 → if i < length t && f (at t i) { skip_from k f t (i + 1u64) } else { i } } }
val skip : (char ⇒ bool) ⇒ str ⇒ uint64 ⇒ uint64 = fun f t i { skip_from (sized (length t)) f t i }
val part_of : str ⇒ uint64 ⇒ uint64 ⇒ str = fun t i j { if i < j { array_init 0u64 (j - i - 1u64) (fun k { at t (i + k) }) } else { "" } }
// The number in base 10 or 16 that begins at [i].
val rec #loop number_from : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ str ⇒ uint64 ⇒ uint64 ⇒ uint64 = fun k base t i n {
  case k {
    0u64     → n
    k + 1u64 →
      let c = lowercase (at t i);
      let d = if is_digit c { u8_to_u64 c - 48u64 } else { if char_between 'a' 'f' c { u8_to_u64 c - 87u64 } else { 99u64 } };
      if d < base { number_from k base t (i + 1u64) (n * base + d) } else { n } } }
val read_number : uint64 ⇒ str ⇒ uint64 ⇒ uint64 = fun base t i { number_from (sized 20u64) base t i 0u64 }

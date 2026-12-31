// Lists of characters, to build a string from its parts, and the numbers in decimal.
include lib.bool
include lib.list
include lib.uint64
include lib.uint64_rec
include lib.uint8
include lib.array
include lib.string

type chars = list⟨char⟩

//// From a list to a string, and back ////////////////////////////////////////

val rec #loop fill : str ⇒ uint64 ⇒ chars ⇒ str = fun s i l {
  case l {
    []     → s
    c :: l → if inside s i { fill (array_update s i c) (i + 1u64) l } else { s }
  }
}
val rec #loop chars_length : chars ⇒ uint64 ⇒ uint64 = fun l n {
  case l { [] → n | c :: l → chars_length l (n + 1u64) }
}
val of_chars : chars ⇒ str = fun l {
  case l { [] → "" | c :: _ → fill (array_make 0u64 (chars_length l 0u64 - 1u64) c) 0u64 l }
}
val rec #loop chars_from : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ chars ⇒ chars = fun d s i l {
  case d {
    0u64 → l
    p + 1u64 → if inside s i { let l : chars = array_get s i :: l; chars_from p s (i - 1u64) l } else { l }
  }
}
val to_chars : str ⇒ chars = fun s { chars_from (sized (length s)) s (array_max s) [] }

//// Strings that follow each other /////////////////////////////////////////

val rec total_length : list⟨str⟩ ⇒ uint64 = fun l { case l { [] → 0u64 | s :: l → length s + total_length l } }
// Copy [k] characters of [t] from [j], into [s] from [i].
val rec #loop put_from : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ str ⇒ uint64 ⇒ str = fun k s i t j {
  case k {
    0u64     → s
    k + 1u64 →
      if inside s i && inside t j { put_from k (array_update s i (array_get t j)) (i + 1u64) t (j + 1u64) } else { s } } }
val rec #loop put_all : str ⇒ uint64 ⇒ list⟨str⟩ ⇒ str = fun s i l {
  case l { [] → s | t :: l → let n = length t; put_all (put_from (sized n) s i t (array_min t)) (i + n) l } }
val concat : list⟨str⟩ ⇒ str = fun l {
  let n = total_length l;
  if n =? 0u64 { "" } else { put_all (array_make 0u64 (n - 1u64) ' ') 0u64 l } }

val at : str ⇒ uint64 ⇒ char = fun t i { if inside t i { array_get t i } else { 0u8 } }

//// Numbers /////////////////////////////////////////////////////////////////

val digit : uint64 ⇒ char = fun d { u8_of_u64 (if d < 10u64 { d + 48u64 } else { d + 87u64 }) }

val rec decimal_from : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ chars ⇒ chars = fun k n l {
  case k {
    0u64 → l
    p + 1u64 →
      let l : chars = digit (n % 10u64) :: l;
      if n < 10u64 { l } else { decimal_from p (n / 10u64) l }
  }
}

val decimal : uint64 ⇒ str = fun n { of_chars (decimal_from (sized 20u64) n []) }
// The value of a digit in hexadecimal, or 99.
val digit_value : char ⇒ uint64 = fun c {
  if is_digit c { u8_to_u64 c - 48u64 } else {
    if char_between 'a' 'f' (lowercase c) { u8_to_u64 (lowercase c) - 87u64 } else { 99u64 } }
}

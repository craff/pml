// Characters are bytes, and strings are arrays of characters: "abc" has the indexes from
// 0u64 to 2u64. The indexes may have another type, for instance "abc"i32.
include lib.bool
include lib.comparison
include lib.nat
include lib.uint64
include lib.uint8
include lib.array
include lib.index
include lib.array_ops

type char = uint8
type string⟨i⟩ = array⟨i,char⟩
type str = string⟨uint64⟩

//// Characters //////////////////////////////////////////////////////////////

val char_between : char ⇒ char ⇒ char ⇒ bool = fun a b c { a ≤₈ c && c ≤₈ b }
val is_digit : char ⇒ bool = fun c { char_between '0' '9' c }
val is_lower : char ⇒ bool = fun c { char_between 'a' 'z' c }
val is_upper : char ⇒ bool = fun c { char_between 'A' 'Z' c }
val is_blank : char ⇒ bool = fun c {
  if c =?₈ ' ' { true } else { char_between '\t' '\r' c } }

// Only for the ASCII letters.
val lowercase : char ⇒ char = fun c { if is_upper c { c +₈ 32u8 } else { c } }
val uppercase : char ⇒ char = fun c { if is_lower c { c -₈ 32u8 } else { c } }

val char_compare : char ⇒ char ⇒ cmp = fun a b {
  if a <₈ b { Ls } else { if a =?₈ b { Eq } else { Gr } } }

//// Strings /////////////////////////////////////////////////////////////////

val length : str ⇒ uint64 = fun s { array_size index_u64 s }
val str_compare : str ⇒ str ⇒ cmp = fun s t { array_compare index_u64 index_u64 char_compare s t }
val str_equal : str ⇒ str ⇒ bool = fun s t { array_equal index_u64 index_u64 char_compare s t }

val str_map : (char ⇒ char) ⇒ str ⇒ str = fun f s { array_map f s }
val of_char : char ⇒ str = fun c { array_make 0u64 0u64 c }

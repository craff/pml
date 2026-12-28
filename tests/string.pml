// Literals of characters and strings.
include lib.bool
include lib.nat
include lib.uint64
include lib.uint8
include lib.int32
include lib.array
include lib.array_ops
include lib.string

val escapes : str = "a\"b\\\n\x41 // é"
val g1 : array_get escapes 5u64 ≡ 'A' = qed
val g2 : array_max escapes ≡ 11u64 = qed
val g3 : '\'' ≡ 39u8 = qed
val g4 : '\xfF' ≡ 255u8 = qed
val g5 : inside "" 0u64 ≡ false = qed
val g6 : "ab" ≡ [| 'a', 'b' |] = qed
val g7 : is_digit '7' = qed

// The type of the indexes is after the literal.
val s32 : string⟨int32⟩ = "abc"i32
val s8  : string⟨uint8⟩ = "abc"u8
val ¬ bad1 : str = "abc"i32
val ¬ bad2 : "ab" ≡ "ac" = qed
val ¬ bad3 : char = "a"
val ¬ bad4 : char = array_get "abc" 3u64

// A quote may still be in a name.
val x' : nat = 0
val f' : nat ⇒ nat = fun x' { x' }
val y  : nat = f' x'

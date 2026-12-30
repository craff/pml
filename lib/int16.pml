// Machine integers: signed, 16 bits.
// The symbols of the operations end with ᵢ₁₆.
include lib.bool
include lib.nat
include lib.uint64
include lib.int64

type int16 = primitive⟨int16⟩

infix (+ᵢ₁₆) = i16_add priority 3 left associative
infix (-ᵢ₁₆) = i16_sub priority 3 left associative
infix (*ᵢ₁₆) = i16_mul priority 2 left associative
infix (/ᵢ₁₆) = i16_div priority 2 left associative
infix (%ᵢ₁₆) = i16_rem priority 2 left associative
infix (≤ᵢ₁₆) = i16_leq priority 5 non associative
infix (<ᵢ₁₆) = i16_lt priority 5 non associative
infix (=?ᵢ₁₆) = i16_eq priority 5 non associative

val (+ᵢ₁₆) : int16 ⇒ int16 ⇒ int16 = primitive int16_add
val (-ᵢ₁₆) : int16 ⇒ int16 ⇒ int16 = primitive int16_sub
val (*ᵢ₁₆) : int16 ⇒ int16 ⇒ int16 = primitive int16_mul
val (≤ᵢ₁₆) : int16 ⇒ int16 ⇒ bool = primitive int16_leq
val (<ᵢ₁₆) : int16 ⇒ int16 ⇒ bool = primitive int16_lt
val (=?ᵢ₁₆) : int16 ⇒ int16 ⇒ bool = primitive int16_eq

type non_zero_i16 = ∃n, n∈(int16 | (n =?ᵢ₁₆ 0i16) ≡ false)

val (/ᵢ₁₆) : int16 ⇒ non_zero_i16 ⇒ int16 = primitive int16_div
val (%ᵢ₁₆) : int16 ⇒ non_zero_i16 ⇒ int16 = primitive int16_rem

// Operations on the bits. The shifts may be larger than the size: the first one fills with zeros,
// and the second one fills with the sign.
val i16_and : int16 ⇒ int16 ⇒ int16 = primitive int16_and
val i16_or  : int16 ⇒ int16 ⇒ int16 = primitive int16_or
val i16_xor : int16 ⇒ int16 ⇒ int16 = primitive int16_xor
val i16_shl : int16 ⇒ int16 ⇒ int16 = primitive int16_shl
val i16_shr : int16 ⇒ int16 ⇒ int16 = primitive int16_shr

// Conversions: the second one only keeps the lowest bits.
val i16_to_i64 : int16 ⇒ int64 = primitive int16_to_int64
val i16_of_i64 : int64 ⇒ int16 = primitive int64_to_int16

//// Laws: the operations are the ones of int64, followed by a conversion.

val i16_of_to : ∀x∈int16, i16_of_i64 (i16_to_i64 x) ≡ x = fun x { axiom }
val i16_min : ∀x∈int16, -32768i64 ≤ᵢ₆₄ i16_to_i64 x = fun x { axiom }
val i16_max : ∀x∈int16, i16_to_i64 x ≤ᵢ₆₄ 32767i64 = fun x { axiom }
val i16_to_of : ∀n∈int64, -32768i64 ≤ᵢ₆₄ n ⇒ n ≤ᵢ₆₄ 32767i64 ⇒ i16_to_i64 (i16_of_i64 n) ≡ n =
  fun n h1 h2 { axiom }
val i16_add_law : ∀x y∈int16, x +ᵢ₁₆ y ≡ i16_of_i64 (i16_to_i64 x +ᵢ₆₄ i16_to_i64 y) = fun x y { axiom }
val i16_sub_law : ∀x y∈int16, x -ᵢ₁₆ y ≡ i16_of_i64 (i16_to_i64 x -ᵢ₆₄ i16_to_i64 y) = fun x y { axiom }
val i16_mul_law : ∀x y∈int16, x *ᵢ₁₆ y ≡ i16_of_i64 (i16_to_i64 x *ᵢ₆₄ i16_to_i64 y) = fun x y { axiom }
val i16_div_law : ∀x∈int16, ∀y∈non_zero_i16, x /ᵢ₁₆ y ≡ i16_of_i64 (i16_to_i64 x /ᵢ₆₄ i16_to_i64 y) = fun x y { axiom }
val i16_rem_law : ∀x∈int16, ∀y∈non_zero_i16, x %ᵢ₁₆ y ≡ i16_of_i64 (i16_to_i64 x %ᵢ₆₄ i16_to_i64 y) = fun x y { axiom }
val i16_leq_law : ∀x y∈int16, (x ≤ᵢ₁₆ y) ≡ (i16_to_i64 x ≤ᵢ₆₄ i16_to_i64 y) = fun x y { axiom }
val i16_lt_law : ∀x y∈int16, (x <ᵢ₁₆ y) ≡ (i16_to_i64 x <ᵢ₆₄ i16_to_i64 y) = fun x y { axiom }
val i16_eq_law : ∀x y∈int16, (x =?ᵢ₁₆ y) ≡ (i16_to_i64 x =?ᵢ₆₄ i16_to_i64 y) = fun x y { axiom }

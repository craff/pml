// Machine integers: signed, 8 bits.
// The symbols of the operations end with ᵢ₈.
include lib.bool
include lib.nat
include lib.uint64
include lib.int64

type int8 = primitive⟨int8⟩

infix (+ᵢ₈) = i8_add priority 3 left associative
infix (-ᵢ₈) = i8_sub priority 3 left associative
infix (*ᵢ₈) = i8_mul priority 2 left associative
infix (/ᵢ₈) = i8_div priority 2 left associative
infix (%ᵢ₈) = i8_rem priority 2 left associative
infix (≤ᵢ₈) = i8_leq priority 5 non associative
infix (<ᵢ₈) = i8_lt priority 5 non associative
infix (=?ᵢ₈) = i8_eq priority 5 non associative

val (+ᵢ₈) : int8 ⇒ int8 ⇒ int8 = primitive int8_add
val (-ᵢ₈) : int8 ⇒ int8 ⇒ int8 = primitive int8_sub
val (*ᵢ₈) : int8 ⇒ int8 ⇒ int8 = primitive int8_mul
val (≤ᵢ₈) : int8 ⇒ int8 ⇒ bool = primitive int8_leq
val (<ᵢ₈) : int8 ⇒ int8 ⇒ bool = primitive int8_lt
val (=?ᵢ₈) : int8 ⇒ int8 ⇒ bool = primitive int8_eq

type non_zero_i8 = ∃n, n∈(int8 | (n =?ᵢ₈ 0i8) ≡ false)

val (/ᵢ₈) : int8 ⇒ non_zero_i8 ⇒ int8 = primitive int8_div
val (%ᵢ₈) : int8 ⇒ non_zero_i8 ⇒ int8 = primitive int8_rem

// Operations on the bits. The shifts may be larger than the size: the first one fills with zeros,
// and the second one fills with the sign.
val i8_and : int8 ⇒ int8 ⇒ int8 = primitive int8_and
val i8_or  : int8 ⇒ int8 ⇒ int8 = primitive int8_or
val i8_xor : int8 ⇒ int8 ⇒ int8 = primitive int8_xor
val i8_shl : int8 ⇒ int8 ⇒ int8 = primitive int8_shl
val i8_shr : int8 ⇒ int8 ⇒ int8 = primitive int8_shr

// Conversions: the second one only keeps the lowest bits.
val i8_to_i64 : int8 ⇒ int64 = primitive int8_to_int64
val i8_of_i64 : int64 ⇒ int8 = primitive int64_to_int8

//// Laws: the operations are the ones of int64, followed by a conversion.

val i8_of_to : ∀x∈int8, i8_of_i64 (i8_to_i64 x) ≡ x = fun x { axiom }
val i8_min : ∀x∈int8, -128i64 ≤ᵢ₆₄ i8_to_i64 x = fun x { axiom }
val i8_max : ∀x∈int8, i8_to_i64 x ≤ᵢ₆₄ 127i64 = fun x { axiom }
val i8_to_of : ∀n∈int64, -128i64 ≤ᵢ₆₄ n ⇒ n ≤ᵢ₆₄ 127i64 ⇒ i8_to_i64 (i8_of_i64 n) ≡ n =
  fun n h1 h2 { axiom }
val i8_add_law : ∀x y∈int8, x +ᵢ₈ y ≡ i8_of_i64 (i8_to_i64 x +ᵢ₆₄ i8_to_i64 y) = fun x y { axiom }
val i8_sub_law : ∀x y∈int8, x -ᵢ₈ y ≡ i8_of_i64 (i8_to_i64 x -ᵢ₆₄ i8_to_i64 y) = fun x y { axiom }
val i8_mul_law : ∀x y∈int8, x *ᵢ₈ y ≡ i8_of_i64 (i8_to_i64 x *ᵢ₆₄ i8_to_i64 y) = fun x y { axiom }
val i8_div_law : ∀x∈int8, ∀y∈non_zero_i8, x /ᵢ₈ y ≡ i8_of_i64 (i8_to_i64 x /ᵢ₆₄ i8_to_i64 y) = fun x y { axiom }
val i8_rem_law : ∀x∈int8, ∀y∈non_zero_i8, x %ᵢ₈ y ≡ i8_of_i64 (i8_to_i64 x %ᵢ₆₄ i8_to_i64 y) = fun x y { axiom }
val i8_leq_law : ∀x y∈int8, (x ≤ᵢ₈ y) ≡ (i8_to_i64 x ≤ᵢ₆₄ i8_to_i64 y) = fun x y { axiom }
val i8_lt_law : ∀x y∈int8, (x <ᵢ₈ y) ≡ (i8_to_i64 x <ᵢ₆₄ i8_to_i64 y) = fun x y { axiom }
val i8_eq_law : ∀x y∈int8, (x =?ᵢ₈ y) ≡ (i8_to_i64 x =?ᵢ₆₄ i8_to_i64 y) = fun x y { axiom }

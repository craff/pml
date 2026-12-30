// Machine integers: signed, 32 bits.
// The symbols of the operations end with ᵢ₃₂.
include lib.bool
include lib.nat
include lib.uint64
include lib.int64

type int32 = primitive⟨int32⟩

infix (+ᵢ₃₂) = i32_add priority 3 left associative
infix (-ᵢ₃₂) = i32_sub priority 3 left associative
infix (*ᵢ₃₂) = i32_mul priority 2 left associative
infix (/ᵢ₃₂) = i32_div priority 2 left associative
infix (%ᵢ₃₂) = i32_rem priority 2 left associative
infix (≤ᵢ₃₂) = i32_leq priority 5 non associative
infix (<ᵢ₃₂) = i32_lt priority 5 non associative
infix (=?ᵢ₃₂) = i32_eq priority 5 non associative

val (+ᵢ₃₂) : int32 ⇒ int32 ⇒ int32 = primitive int32_add
val (-ᵢ₃₂) : int32 ⇒ int32 ⇒ int32 = primitive int32_sub
val (*ᵢ₃₂) : int32 ⇒ int32 ⇒ int32 = primitive int32_mul
val (≤ᵢ₃₂) : int32 ⇒ int32 ⇒ bool = primitive int32_leq
val (<ᵢ₃₂) : int32 ⇒ int32 ⇒ bool = primitive int32_lt
val (=?ᵢ₃₂) : int32 ⇒ int32 ⇒ bool = primitive int32_eq

type non_zero_i32 = ∃n, n∈(int32 | (n =?ᵢ₃₂ 0i32) ≡ false)

val (/ᵢ₃₂) : int32 ⇒ non_zero_i32 ⇒ int32 = primitive int32_div
val (%ᵢ₃₂) : int32 ⇒ non_zero_i32 ⇒ int32 = primitive int32_rem

// Operations on the bits. The shifts may be larger than the size: the first one fills with zeros,
// and the second one fills with the sign.
val i32_and : int32 ⇒ int32 ⇒ int32 = primitive int32_and
val i32_or  : int32 ⇒ int32 ⇒ int32 = primitive int32_or
val i32_xor : int32 ⇒ int32 ⇒ int32 = primitive int32_xor
val i32_shl : int32 ⇒ int32 ⇒ int32 = primitive int32_shl
val i32_shr : int32 ⇒ int32 ⇒ int32 = primitive int32_shr

// Conversions: the second one only keeps the lowest bits.
val i32_to_i64 : int32 ⇒ int64 = primitive int32_to_int64
val i32_of_i64 : int64 ⇒ int32 = primitive int64_to_int32

//// Laws: the operations are the ones of int64, followed by a conversion.

val i32_of_to : ∀x∈int32, i32_of_i64 (i32_to_i64 x) ≡ x = fun x { axiom }
val i32_min : ∀x∈int32, -2147483648i64 ≤ᵢ₆₄ i32_to_i64 x = fun x { axiom }
val i32_max : ∀x∈int32, i32_to_i64 x ≤ᵢ₆₄ 2147483647i64 = fun x { axiom }
val i32_to_of : ∀n∈int64, -2147483648i64 ≤ᵢ₆₄ n ⇒ n ≤ᵢ₆₄ 2147483647i64 ⇒ i32_to_i64 (i32_of_i64 n) ≡ n =
  fun n h1 h2 { axiom }
val i32_add_law : ∀x y∈int32, x +ᵢ₃₂ y ≡ i32_of_i64 (i32_to_i64 x +ᵢ₆₄ i32_to_i64 y) = fun x y { axiom }
val i32_sub_law : ∀x y∈int32, x -ᵢ₃₂ y ≡ i32_of_i64 (i32_to_i64 x -ᵢ₆₄ i32_to_i64 y) = fun x y { axiom }
val i32_mul_law : ∀x y∈int32, x *ᵢ₃₂ y ≡ i32_of_i64 (i32_to_i64 x *ᵢ₆₄ i32_to_i64 y) = fun x y { axiom }
val i32_div_law : ∀x∈int32, ∀y∈non_zero_i32, x /ᵢ₃₂ y ≡ i32_of_i64 (i32_to_i64 x /ᵢ₆₄ i32_to_i64 y) = fun x y { axiom }
val i32_rem_law : ∀x∈int32, ∀y∈non_zero_i32, x %ᵢ₃₂ y ≡ i32_of_i64 (i32_to_i64 x %ᵢ₆₄ i32_to_i64 y) = fun x y { axiom }
val i32_leq_law : ∀x y∈int32, (x ≤ᵢ₃₂ y) ≡ (i32_to_i64 x ≤ᵢ₆₄ i32_to_i64 y) = fun x y { axiom }
val i32_lt_law : ∀x y∈int32, (x <ᵢ₃₂ y) ≡ (i32_to_i64 x <ᵢ₆₄ i32_to_i64 y) = fun x y { axiom }
val i32_eq_law : ∀x y∈int32, (x =?ᵢ₃₂ y) ≡ (i32_to_i64 x =?ᵢ₆₄ i32_to_i64 y) = fun x y { axiom }

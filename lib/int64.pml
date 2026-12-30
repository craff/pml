// Machine integers: signed, 64 bits.
// The symbols of the operations end with ᵢ₆₄.
include lib.bool
include lib.nat
include lib.uint64

type int64 = primitive⟨int64⟩

infix (+ᵢ₆₄) = i64_add priority 3 left associative
infix (-ᵢ₆₄) = i64_sub priority 3 left associative
infix (*ᵢ₆₄) = i64_mul priority 2 left associative
infix (/ᵢ₆₄) = i64_div priority 2 left associative
infix (%ᵢ₆₄) = i64_rem priority 2 left associative
infix (≤ᵢ₆₄) = i64_leq priority 5 non associative
infix (<ᵢ₆₄) = i64_lt priority 5 non associative
infix (=?ᵢ₆₄) = i64_eq priority 5 non associative

val (+ᵢ₆₄) : int64 ⇒ int64 ⇒ int64 = primitive int64_add
val (-ᵢ₆₄) : int64 ⇒ int64 ⇒ int64 = primitive int64_sub
val (*ᵢ₆₄) : int64 ⇒ int64 ⇒ int64 = primitive int64_mul
val (≤ᵢ₆₄) : int64 ⇒ int64 ⇒ bool = primitive int64_leq
val (<ᵢ₆₄) : int64 ⇒ int64 ⇒ bool = primitive int64_lt
val (=?ᵢ₆₄) : int64 ⇒ int64 ⇒ bool = primitive int64_eq

type non_zero_i64 = ∃n, n∈(int64 | (n =?ᵢ₆₄ 0i64) ≡ false)

val (/ᵢ₆₄) : int64 ⇒ non_zero_i64 ⇒ int64 = primitive int64_div
val (%ᵢ₆₄) : int64 ⇒ non_zero_i64 ⇒ int64 = primitive int64_rem

// The same bits, without sign.
val i64_to_u64 : int64 ⇒ uint64 = primitive int64_to_uint64
val i64_of_u64 : uint64 ⇒ int64 = primitive uint64_to_int64

// Operations on the bits. The shifts may be larger than the size: the first one fills with zeros,
// and the second one fills with the sign.
val i64_and : int64 ⇒ int64 ⇒ int64 = primitive int64_and
val i64_or  : int64 ⇒ int64 ⇒ int64 = primitive int64_or
val i64_xor : int64 ⇒ int64 ⇒ int64 = primitive int64_xor
val i64_shl : int64 ⇒ int64 ⇒ int64 = primitive int64_shl
val i64_shr : int64 ⇒ int64 ⇒ int64 = primitive int64_shr

//// Laws: the operations are the ones of uint64, on the same bits.

val i64_of_to : ∀x∈int64, i64_of_u64 (i64_to_u64 x) ≡ x = fun x { axiom }
val i64_to_of : ∀n∈uint64, i64_to_u64 (i64_of_u64 n) ≡ n = fun n { axiom }
val i64_add_law : ∀x y∈int64, x +ᵢ₆₄ y ≡ i64_of_u64 (i64_to_u64 x + i64_to_u64 y) = fun x y { axiom }
val i64_sub_law : ∀x y∈int64, x -ᵢ₆₄ y ≡ i64_of_u64 (i64_to_u64 x - i64_to_u64 y) = fun x y { axiom }
val i64_mul_law : ∀x y∈int64, x *ᵢ₆₄ y ≡ i64_of_u64 (i64_to_u64 x * i64_to_u64 y) = fun x y { axiom }
val i64_leq_law : ∀x y∈int64, (x ≤ᵢ₆₄ y) ≡ (i64_to_u64 x + 9223372036854775808u64 ≤ i64_to_u64 y + 9223372036854775808u64) =
  fun x y { axiom }
val i64_lt_law : ∀x y∈int64, (x <ᵢ₆₄ y) ≡ (i64_to_u64 x + 9223372036854775808u64 < i64_to_u64 y + 9223372036854775808u64) =
  fun x y { axiom }
val i64_eq_law : ∀x y∈int64, (x =?ᵢ₆₄ y) ≡ (i64_to_u64 x =? i64_to_u64 y) = fun x y { axiom }
val i64_div_mod : ∀x∈int64, ∀y∈non_zero_i64, x ≡ (x /ᵢ₆₄ y) *ᵢ₆₄ y +ᵢ₆₄ x %ᵢ₆₄ y = fun x y { axiom }

// Machine integers: unsigned, 16 bits.
// The symbols of the operations end with ₁₆.
include lib.bool
include lib.nat
include lib.uint64

type uint16 = primitive⟨uint16⟩

infix (+₁₆) = u16_add priority 3 left associative
infix (-₁₆) = u16_sub priority 3 left associative
infix (*₁₆) = u16_mul priority 2 left associative
infix (/₁₆) = u16_div priority 2 left associative
infix (%₁₆) = u16_rem priority 2 left associative
infix (≤₁₆) = u16_leq priority 5 non associative
infix (<₁₆) = u16_lt priority 5 non associative
infix (=?₁₆) = u16_eq priority 5 non associative

val (+₁₆) : uint16 ⇒ uint16 ⇒ uint16 = primitive uint16_add
val (-₁₆) : uint16 ⇒ uint16 ⇒ uint16 = primitive uint16_sub
val (*₁₆) : uint16 ⇒ uint16 ⇒ uint16 = primitive uint16_mul
val (≤₁₆) : uint16 ⇒ uint16 ⇒ bool = primitive uint16_leq
val (<₁₆) : uint16 ⇒ uint16 ⇒ bool = primitive uint16_lt
val (=?₁₆) : uint16 ⇒ uint16 ⇒ bool = primitive uint16_eq

type pos_u16 = ∃n, n∈(uint16 | 0u16 <₁₆ n)

val (/₁₆) : uint16 ⇒ pos_u16 ⇒ uint16 = primitive uint16_div
val (%₁₆) : uint16 ⇒ pos_u16 ⇒ uint16 = primitive uint16_rem

// Operations on the bits. The shifts may be larger than the size: the first one fills with zeros,
// and the second one fills with zeros.
val u16_and : uint16 ⇒ uint16 ⇒ uint16 = primitive uint16_and
val u16_or  : uint16 ⇒ uint16 ⇒ uint16 = primitive uint16_or
val u16_xor : uint16 ⇒ uint16 ⇒ uint16 = primitive uint16_xor
val u16_shl : uint16 ⇒ uint16 ⇒ uint16 = primitive uint16_shl
val u16_shr : uint16 ⇒ uint16 ⇒ uint16 = primitive uint16_shr

// Conversions: the second one only keeps the lowest bits.
val u16_to_u64 : uint16 ⇒ uint64 = primitive uint16_to_uint64
val u16_of_u64 : uint64 ⇒ uint16 = primitive uint64_to_uint16

//// Laws: the operations are the ones of uint64, followed by a conversion.

val u16_of_to : ∀x∈uint16, u16_of_u64 (u16_to_u64 x) ≡ x = fun x { axiom }
val u16_max : ∀x∈uint16, u16_to_u64 x < 65536u64 = fun x { axiom }
val u16_to_of : ∀n∈uint64, u16_to_u64 (u16_of_u64 n) ≡ n % 65536u64 = fun n { axiom }
val u16_add_law : ∀x y∈uint16, x +₁₆ y ≡ u16_of_u64 (u16_to_u64 x + u16_to_u64 y) = fun x y { axiom }
val u16_sub_law : ∀x y∈uint16, x -₁₆ y ≡ u16_of_u64 (u16_to_u64 x - u16_to_u64 y) = fun x y { axiom }
val u16_mul_law : ∀x y∈uint16, x *₁₆ y ≡ u16_of_u64 (u16_to_u64 x * u16_to_u64 y) = fun x y { axiom }
val u16_div_law : ∀x∈uint16, ∀y∈pos_u16, x /₁₆ y ≡ u16_of_u64 (u16_to_u64 x / u16_to_u64 y) = fun x y { axiom }
val u16_rem_law : ∀x∈uint16, ∀y∈pos_u16, x %₁₆ y ≡ u16_of_u64 (u16_to_u64 x % u16_to_u64 y) = fun x y { axiom }
val u16_leq_law : ∀x y∈uint16, (x ≤₁₆ y) ≡ (u16_to_u64 x ≤ u16_to_u64 y) = fun x y { axiom }
val u16_lt_law : ∀x y∈uint16, (x <₁₆ y) ≡ (u16_to_u64 x < u16_to_u64 y) = fun x y { axiom }
val u16_eq_law : ∀x y∈uint16, (x =?₁₆ y) ≡ (u16_to_u64 x =? u16_to_u64 y) = fun x y { axiom }

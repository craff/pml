// Machine integers: unsigned, 8 bits.
// The symbols of the operations end with ₈.
include lib.bool
include lib.nat
include lib.uint64

type uint8 = primitive⟨uint8⟩

infix (+₈) = u8_add priority 3 left associative
infix (-₈) = u8_sub priority 3 left associative
infix (*₈) = u8_mul priority 2 left associative
infix (/₈) = u8_div priority 2 left associative
infix (%₈) = u8_rem priority 2 left associative
infix (≤₈) = u8_leq priority 5 non associative
infix (<₈) = u8_lt priority 5 non associative
infix (=?₈) = u8_eq priority 5 non associative

val (+₈) : uint8 ⇒ uint8 ⇒ uint8 = primitive uint8_add
val (-₈) : uint8 ⇒ uint8 ⇒ uint8 = primitive uint8_sub
val (*₈) : uint8 ⇒ uint8 ⇒ uint8 = primitive uint8_mul
val (≤₈) : uint8 ⇒ uint8 ⇒ bool = primitive uint8_leq
val (<₈) : uint8 ⇒ uint8 ⇒ bool = primitive uint8_lt
val (=?₈) : uint8 ⇒ uint8 ⇒ bool = primitive uint8_eq

type pos_u8 = ∃n, n∈(uint8 | 0u8 <₈ n)

val (/₈) : uint8 ⇒ pos_u8 ⇒ uint8 = primitive uint8_div
val (%₈) : uint8 ⇒ pos_u8 ⇒ uint8 = primitive uint8_rem

// Operations on the bits. The shifts may be larger than the size: the first one fills with zeros,
// and the second one fills with zeros.
val u8_and : uint8 ⇒ uint8 ⇒ uint8 = primitive uint8_and
val u8_or  : uint8 ⇒ uint8 ⇒ uint8 = primitive uint8_or
val u8_xor : uint8 ⇒ uint8 ⇒ uint8 = primitive uint8_xor
val u8_shl : uint8 ⇒ uint8 ⇒ uint8 = primitive uint8_shl
val u8_shr : uint8 ⇒ uint8 ⇒ uint8 = primitive uint8_shr

// Conversions: the second one only keeps the lowest bits.
val u8_to_u64 : uint8 ⇒ uint64 = primitive uint8_to_uint64
val u8_of_u64 : uint64 ⇒ uint8 = primitive uint64_to_uint8

//// Laws: the operations are the ones of uint64, followed by a conversion.

val u8_of_to : ∀x∈uint8, u8_of_u64 (u8_to_u64 x) ≡ x = fun x { axiom }
val u8_max : ∀x∈uint8, u8_to_u64 x < 256u64 = fun x { axiom }
val u8_to_of : ∀n∈uint64, u8_to_u64 (u8_of_u64 n) ≡ n % 256u64 = fun n { axiom }
val u8_add_law : ∀x y∈uint8, x +₈ y ≡ u8_of_u64 (u8_to_u64 x + u8_to_u64 y) = fun x y { axiom }
val u8_sub_law : ∀x y∈uint8, x -₈ y ≡ u8_of_u64 (u8_to_u64 x - u8_to_u64 y) = fun x y { axiom }
val u8_mul_law : ∀x y∈uint8, x *₈ y ≡ u8_of_u64 (u8_to_u64 x * u8_to_u64 y) = fun x y { axiom }
val u8_div_law : ∀x∈uint8, ∀y∈pos_u8, x /₈ y ≡ u8_of_u64 (u8_to_u64 x / u8_to_u64 y) = fun x y { axiom }
val u8_rem_law : ∀x∈uint8, ∀y∈pos_u8, x %₈ y ≡ u8_of_u64 (u8_to_u64 x % u8_to_u64 y) = fun x y { axiom }
val u8_leq_law : ∀x y∈uint8, (x ≤₈ y) ≡ (u8_to_u64 x ≤ u8_to_u64 y) = fun x y { axiom }
val u8_lt_law : ∀x y∈uint8, (x <₈ y) ≡ (u8_to_u64 x < u8_to_u64 y) = fun x y { axiom }
val u8_eq_law : ∀x y∈uint8, (x =?₈ y) ≡ (u8_to_u64 x =? u8_to_u64 y) = fun x y { axiom }

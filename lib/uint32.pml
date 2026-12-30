// Machine integers: unsigned, 32 bits.
// The symbols of the operations end with ₃₂.
include lib.bool
include lib.nat
include lib.uint64

type uint32 = primitive⟨uint32⟩

infix (+₃₂) = u32_add priority 3 left associative
infix (-₃₂) = u32_sub priority 3 left associative
infix (*₃₂) = u32_mul priority 2 left associative
infix (/₃₂) = u32_div priority 2 left associative
infix (%₃₂) = u32_rem priority 2 left associative
infix (≤₃₂) = u32_leq priority 5 non associative
infix (<₃₂) = u32_lt priority 5 non associative
infix (=?₃₂) = u32_eq priority 5 non associative

val (+₃₂) : uint32 ⇒ uint32 ⇒ uint32 = primitive uint32_add
val (-₃₂) : uint32 ⇒ uint32 ⇒ uint32 = primitive uint32_sub
val (*₃₂) : uint32 ⇒ uint32 ⇒ uint32 = primitive uint32_mul
val (≤₃₂) : uint32 ⇒ uint32 ⇒ bool = primitive uint32_leq
val (<₃₂) : uint32 ⇒ uint32 ⇒ bool = primitive uint32_lt
val (=?₃₂) : uint32 ⇒ uint32 ⇒ bool = primitive uint32_eq

type pos_u32 = ∃n, n∈(uint32 | 0u32 <₃₂ n)

val (/₃₂) : uint32 ⇒ pos_u32 ⇒ uint32 = primitive uint32_div
val (%₃₂) : uint32 ⇒ pos_u32 ⇒ uint32 = primitive uint32_rem

// Operations on the bits. The shifts may be larger than the size: the first one fills with zeros,
// and the second one fills with zeros.
val u32_and : uint32 ⇒ uint32 ⇒ uint32 = primitive uint32_and
val u32_or  : uint32 ⇒ uint32 ⇒ uint32 = primitive uint32_or
val u32_xor : uint32 ⇒ uint32 ⇒ uint32 = primitive uint32_xor
val u32_shl : uint32 ⇒ uint32 ⇒ uint32 = primitive uint32_shl
val u32_shr : uint32 ⇒ uint32 ⇒ uint32 = primitive uint32_shr

// Conversions: the second one only keeps the lowest bits.
val u32_to_u64 : uint32 ⇒ uint64 = primitive uint32_to_uint64
val u32_of_u64 : uint64 ⇒ uint32 = primitive uint64_to_uint32

//// Laws: the operations are the ones of uint64, followed by a conversion.

val u32_of_to : ∀x∈uint32, u32_of_u64 (u32_to_u64 x) ≡ x = fun x { axiom }
val u32_max : ∀x∈uint32, u32_to_u64 x < 4294967296u64 = fun x { axiom }
val u32_to_of : ∀n∈uint64, u32_to_u64 (u32_of_u64 n) ≡ n % 4294967296u64 = fun n { axiom }
val u32_add_law : ∀x y∈uint32, x +₃₂ y ≡ u32_of_u64 (u32_to_u64 x + u32_to_u64 y) = fun x y { axiom }
val u32_sub_law : ∀x y∈uint32, x -₃₂ y ≡ u32_of_u64 (u32_to_u64 x - u32_to_u64 y) = fun x y { axiom }
val u32_mul_law : ∀x y∈uint32, x *₃₂ y ≡ u32_of_u64 (u32_to_u64 x * u32_to_u64 y) = fun x y { axiom }
val u32_div_law : ∀x∈uint32, ∀y∈pos_u32, x /₃₂ y ≡ u32_of_u64 (u32_to_u64 x / u32_to_u64 y) = fun x y { axiom }
val u32_rem_law : ∀x∈uint32, ∀y∈pos_u32, x %₃₂ y ≡ u32_of_u64 (u32_to_u64 x % u32_to_u64 y) = fun x y { axiom }
val u32_leq_law : ∀x y∈uint32, (x ≤₃₂ y) ≡ (u32_to_u64 x ≤ u32_to_u64 y) = fun x y { axiom }
val u32_lt_law : ∀x y∈uint32, (x <₃₂ y) ≡ (u32_to_u64 x < u32_to_u64 y) = fun x y { axiom }
val u32_eq_law : ∀x y∈uint32, (x =?₃₂ y) ≡ (u32_to_u64 x =? u32_to_u64 y) = fun x y { axiom }

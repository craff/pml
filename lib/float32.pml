// Floating point numbers of IEEE 754, 32 bits, rounded to the nearest number.
//
// The equality ≡ separates 0f32 and -0f32, since 1 divided by them gives two results, and there is
// only one "not a number". The equality of the standard is (=?ᶠ₃₂): it is true for the two
// zeros, and false for "not a number" with itself. So it does not give x ≡ y.
include lib.bool
include lib.nat
include lib.uint64
include lib.int64
include lib.int32
include lib.uint32
include lib.float64

type float32 = primitive⟨float32⟩

infix (+ᶠ₃₂) = f32_add priority 3 left associative
infix (-ᶠ₃₂) = f32_sub priority 3 left associative
infix (*ᶠ₃₂) = f32_mul priority 2 left associative
infix (/ᶠ₃₂) = f32_div priority 2 left associative
infix (≤ᶠ₃₂) = f32_leq priority 5 non associative
infix (<ᶠ₃₂) = f32_lt priority 5 non associative
infix (=?ᶠ₃₂) = f32_eq priority 5 non associative

val (+ᶠ₃₂) : float32 ⇒ float32 ⇒ float32 = primitive float32_add
val (-ᶠ₃₂) : float32 ⇒ float32 ⇒ float32 = primitive float32_sub
val (*ᶠ₃₂) : float32 ⇒ float32 ⇒ float32 = primitive float32_mul
val (/ᶠ₃₂) : float32 ⇒ float32 ⇒ float32 = primitive float32_div
val (≤ᶠ₃₂) : float32 ⇒ float32 ⇒ bool = primitive float32_leq
val (<ᶠ₃₂) : float32 ⇒ float32 ⇒ bool = primitive float32_lt
val (=?ᶠ₃₂) : float32 ⇒ float32 ⇒ bool = primitive float32_eq

val f32_sqrt : float32 ⇒ float32 = primitive float32_sqrt
// f32_fma x y z is x * y + z with only one rounding.
val f32_fma : float32 ⇒ float32 ⇒ float32 ⇒ float32 = primitive float32_fma

val f32_opp : float32 ⇒ float32 = fun x { -0f32 -ᶠ₃₂ x }
val f32_abs : float32 ⇒ float32 = fun x { if x ≤ᶠ₃₂ 0f32 { 0f32 -ᶠ₃₂ x } else { x } }

val f32_infinity : float32 = 1f32 /ᶠ₃₂ 0f32
val f32_nan : float32 = 0f32 /ᶠ₃₂ 0f32
val f32_is_nan : float32 ⇒ bool = fun x { if x =?ᶠ₃₂ x { false } else { true } }

// From an integer: the nearest number.
val f32_of_i64 : int64 ⇒ float32 = primitive int64_to_float32
val f32_of_u64 : uint64 ⇒ float32 = primitive uint64_to_float32
// To an integer: the integral part, or the nearest integer of the type if it is too large, and
// 0 for "not a number".
val f32_to_i64 : float32 ⇒ int64 = primitive float32_to_int64
val f32_to_u64 : float32 ⇒ uint64 = primitive float32_to_uint64

// The bits of the number: sign, exponent and mantissa. All the "not a number" give the same bits.
val f32_to_bits : float32 ⇒ uint32 = primitive float32_as_int
val f32_of_bits : uint32 ⇒ float32 = primitive uint32_as_float

// Conversions between the two types.
val f32_to_f64 : float32 ⇒ float64 = primitive float32_to_float64
val f32_of_f64 : float64 ⇒ float32 = primitive float64_to_float32

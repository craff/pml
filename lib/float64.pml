// Floating point numbers of IEEE 754, 64 bits, rounded to the nearest number.
//
// The equality ≡ separates 0f64 and -0f64, since 1 divided by them gives two results, and there is
// only one "not a number". The equality of the standard is (=?ᶠ): it is true for the two
// zeros, and false for "not a number" with itself. So it does not give x ≡ y.
include lib.bool
include lib.nat
include lib.uint64
include lib.int64

type float64 = primitive⟨float64⟩

infix (+ᶠ) = f64_add priority 3 left associative
infix (-ᶠ) = f64_sub priority 3 left associative
infix (*ᶠ) = f64_mul priority 2 left associative
infix (/ᶠ) = f64_div priority 2 left associative
infix (≤ᶠ) = f64_leq priority 5 non associative
infix (<ᶠ) = f64_lt priority 5 non associative
infix (=?ᶠ) = f64_eq priority 5 non associative

val (+ᶠ) : float64 ⇒ float64 ⇒ float64 = primitive float64_add
val (-ᶠ) : float64 ⇒ float64 ⇒ float64 = primitive float64_sub
val (*ᶠ) : float64 ⇒ float64 ⇒ float64 = primitive float64_mul
val (/ᶠ) : float64 ⇒ float64 ⇒ float64 = primitive float64_div
val (≤ᶠ) : float64 ⇒ float64 ⇒ bool = primitive float64_leq
val (<ᶠ) : float64 ⇒ float64 ⇒ bool = primitive float64_lt
val (=?ᶠ) : float64 ⇒ float64 ⇒ bool = primitive float64_eq

val f64_sqrt : float64 ⇒ float64 = primitive float64_sqrt
// f64_fma x y z is x * y + z with only one rounding.
val f64_fma : float64 ⇒ float64 ⇒ float64 ⇒ float64 = primitive float64_fma

val f64_opp : float64 ⇒ float64 = fun x { -0f64 -ᶠ x }
val f64_abs : float64 ⇒ float64 = fun x { if x ≤ᶠ 0f64 { 0f64 -ᶠ x } else { x } }

val f64_infinity : float64 = 1f64 /ᶠ 0f64
val f64_nan : float64 = 0f64 /ᶠ 0f64
val f64_is_nan : float64 ⇒ bool = fun x { if x =?ᶠ x { false } else { true } }

// From an integer: the nearest number.
val f64_of_i64 : int64 ⇒ float64 = primitive int64_to_float64
val f64_of_u64 : uint64 ⇒ float64 = primitive uint64_to_float64
// To an integer: the integral part, or the nearest integer of the type if it is too large, and
// 0 for "not a number".
val f64_to_i64 : float64 ⇒ int64 = primitive float64_to_int64
val f64_to_u64 : float64 ⇒ uint64 = primitive float64_to_uint64

// The bits of the number: sign, exponent and mantissa. All the "not a number" give the same bits.
val f64_to_bits : float64 ⇒ uint64 = primitive float64_as_int
val f64_of_bits : uint64 ⇒ float64 = primitive uint64_as_float

include lib.float64
include lib.float32
include lib.comparison

val sum : 0.1f64 +ᶠ 0.2f64 ≡ 0.30000000000000004f64 = qed
val single : 0.1f32 +ᶠ₃₂ 0.2f32 ≡ 0.3f32 = qed
val convert : f32_to_f64 0.1f32 ≡ 0.10000000149011612f64 = qed
val root : f64_sqrt 2f64 ≡ 1.4142135623730951f64 = qed

// The equality of the standard is true for the two zeros, but they are not the same number,
// since 1 divided by them gives two results.
val zeros : (0f64 =?ᶠ -0f64) ≡ true = qed
val different : 0f64 ≡ -0f64 ⇒ ∀x,x = fun e {
  ✂
}
val opposite : f64_opp 0f64 ≡ -0f64 = qed

// There is one "not a number", which is different from itself for the standard.
val nan : f64_nan ≡ f64_infinity -ᶠ f64_infinity = qed
val nan_nan : (f64_nan =?ᶠ f64_nan) ≡ false = qed

// Error of an addition, without the exact result (Dekker, Knuth).
val lost : (1f64 +ᶠ 1e-17f64) -ᶠ 1f64 ≡ 0f64 = qed
val product_error : f64_fma 0.1f64 0.1f64 (f64_opp (0.1f64 *ᶠ 0.1f64)) ≡ -8.3266726846886737e-19f64 = qed

val to_int : f64_to_i64 -3.7f64 ≡ -3i64 = qed
val too_large : f64_to_i64 1e30f64 ≡ 9223372036854775807i64 = qed
val from_int : f32_of_i64 16777219i64 ≡ 16777220f32 = qed

// In hexadecimal, a number is exactly what is written.
val hexa : 0x1.999999999999ap-4f64 ≡ 0.1f64 = qed
val hexa32 : 0x1.99999ap-4f32 ≡ 0.1f32 = qed
val negative : -0x1p-1074f64 ≡ -5e-324f64 = qed
val bits : f64_to_bits -2f64 ≡ 13835058055282163712u64 = qed
val of_bits : f32_of_bits 1069547520u32 ≡ 1.5f32 = qed
val nan_bits : f64_to_bits (f64_of_bits 18446744073709551615u64) ≡ f64_to_bits f64_nan = qed

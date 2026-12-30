// The exact values of the finite numbers of [float32], and the axioms about the operations.
//
// A finite number is a multiple of 2^-149. With this unit, its value is a mathematical integer,
// so no real number is needed. The axioms are compared to the processor by
// tests/random_float_axioms.py.
include lib.bool
include lib.nat
include lib.uint32
include lib.float32
include lib.float32_parts
include lib.uint64
include lib.uint64_order
include lib.nat_proofs
include lib.int
include lib.int_proofs
include lib.int_ring
include lib.int_abs
include lib.float_format

// The bounds of the mantissa and of the exponent. These are functions, because they are only
// used in the proofs: these numbers are too large to be computed.
val largest32 : {} ⇒ nat = fun _ { to_nat 16777215u64 }
val half32 : {} ⇒ nat = fun _ { to_nat 8388608u64 }
val last32 : {} ⇒ nat = fun _ { to_nat 253u64 }

val one_largest32 : {} ⇒ 1 ≤ₙ largest32 {} = fun _ {
  leq_nat 1u64 16777215u64; to_nat_succ 1u64 {}; to_nat_zero; qed }
val double32 : {} ⇒ S[largest32 {}] ≡ half32 {} +ₙ half32 {} = fun _ {
  let h = 8388608u64; u64_add_nat h h {}; to_nat_succ 16777216u64 {}; qed }
val eight32 : {} ⇒ 8 ≤ₙ half32 {} = fun _ {
  let n = 8u64; leq_nat 8u64 8388608u64;
  to_nat_succ 8u64 {}; to_nat_succ 7u64 {}; to_nat_succ 6u64 {}; to_nat_succ 5u64 {};
  to_nat_succ 4u64 {}; to_nat_succ 3u64 {}; to_nat_succ 2u64 {}; to_nat_succ 1u64 {}; to_nat_zero; qed }

val format32 : {} ⇒ format = fun _ {
  one_largest32 {}; double32 {}; eight32 {}; let b = largest32 {}; let h = half32 {}; let l = last32 {};
  { b = b, h = h, emax = l } }
val bounds32 : {} ⇒ { b : (format32 {}).b ≡ largest32 {} ; emax : (format32 {}).emax ≡ last32 {} } = fun _ {
  one_largest32 {}; double32 {}; eight32 {}; let b = largest32 {}; let h = half32 {}; let l = last32 {};
  { b = {}, emax = {} } }

type finite32 = ∃x, x∈(float32 | f32_finite x)
type number32⟨n⟩ = number⟨format32 {},n⟩

//// Axioms ///////////////////////////////////////////////////////////////////

val signed : bool ⇒ nat ⇒ int = fun negative n { if negative { opp n } else { n } }
val f32_value : float32 ⇒ int = fun x {
  let p = f32_parts x; signed p.negative (to_nat p.mantissa *ₙ pow2 (to_nat p.exponent)) }

val f32_mantissa : ∀x∈float32, u64_leq (f32_parts x).mantissa 16777215u64 = fun x { axiom }

// All the numbers of the format are numbers of [float32].
type mantissa32 = ∃m, m∈(uint64 | u64_leq m 16777215u64)
type exponent32 = ∃e, e∈(uint64 | u64_leq e 253u64)
val f32_make_finite : ∀b∈bool, ∀m∈mantissa32, ∀e∈exponent32, f32_finite (f32_make b m e) =
  fun b m e { axiom }
val f32_make_value : ∀b∈bool, ∀m∈mantissa32, ∀e∈exponent32,
    f32_value (f32_make b m e) ≡ signed b (to_nat m *ₙ pow2 (to_nat e)) = fun b m e { axiom }

// The result of an addition is one of the nearest numbers, and nothing is said about the middle of
// two numbers.
val f32_add_nearest : ∀x y∈finite32, f32_finite (x +ᶠ₃₂ y) ⇒
    nearest⟨format32 {},f32_value (x +ᶠ₃₂ y),f32_value x + f32_value y⟩ = fun x y h z { axiom }

val fits32 : int ⇒ bool = fun t { let a = abs t; not (limit (format32 {}) ≤ₙ a +ₙ a) }
val f32_add_overflow : ∀x y∈finite32, f32_finite (x +ᶠ₃₂ y) ≡ fits32 (f32_value x + f32_value y) =
  fun x y { axiom }

// An infinity or "not a number" never gives a finite sum.
val f32_add_left : ∀x y∈float32, f32_finite (x +ᶠ₃₂ y) ⇒ f32_finite x = fun x y h { axiom }
val f32_add_right : ∀x y∈float32, f32_finite (x +ᶠ₃₂ y) ⇒ f32_finite y = fun x y h { axiom }

val f32_opp_finite : ∀x∈finite32, f32_finite (f32_opp x) = fun x { axiom }
val f32_opp_value : ∀x∈finite32, f32_value (f32_opp x) ≡ opp (f32_value x) = fun x { axiom }
val f32_opp_operand : ∀x∈float32, f32_finite (f32_opp x) ⇒ f32_finite x = fun x h { axiom }
val f32_sub_opp : ∀x y∈float32, x -ᶠ₃₂ y ≡ x +ᶠ₃₂ f32_opp y = fun x y { axiom }

// The exact product of x and y is value x * value y / unit32, and the exact quotient is
// value x * unit32 / value y. These fractions are rounded like the sums. A number that is not finite
// never gives a finite product.
val unit32 : {} ⇒ nat = fun _ { pow2 (to_nat 149u64) }
val fits_over32 : int ⇒ nat ⇒ bool = fun t d { let a = abs t; not (limit (format32 {}) *ₙ d ≤ₙ a +ₙ a) }

val f32_mul_nearest : ∀x y∈finite32, f32_finite (x *ᶠ₃₂ y) ⇒
    nearest_over⟨format32 {},f32_value (x *ᶠ₃₂ y),f32_value x * f32_value y,unit32 {}⟩ = fun x y h z { axiom }
val f32_mul_overflow : ∀x y∈finite32,
    f32_finite (x *ᶠ₃₂ y) ≡ fits_over32 (f32_value x * f32_value y) (unit32 {}) = fun x y { axiom }
val f32_mul_left : ∀x y∈float32, f32_finite (x *ᶠ₃₂ y) ⇒ f32_finite x = fun x y h { axiom }
val f32_mul_right : ∀x y∈float32, f32_finite (x *ᶠ₃₂ y) ⇒ f32_finite y = fun x y h { axiom }

val f32_div_nearest : ∀x y∈finite32, f32_finite (x /ᶠ₃₂ y) ⇒
    nearest_over⟨format32 {},f32_value (x /ᶠ₃₂ y),f32_value x * unit32 {},f32_value y⟩ = fun x y h z { axiom }
val f32_div_overflow : ∀x y∈finite32,
    f32_finite (x /ᶠ₃₂ y) ≡ fits_over32 (f32_value x * unit32 {}) (abs (f32_value y)) = fun x y { axiom }
val f32_div_left : ∀x y∈float32, f32_finite (x /ᶠ₃₂ y) ⇒ f32_finite x = fun x y h { axiom }

// The comparisons are the ones of the values.
val f32_leq_value : ∀x y∈finite32, (x ≤ᶠ₃₂ y) ≡ non_negative (f32_value y - f32_value x) = fun x y { axiom }
val f32_lt_leq : ∀x y∈finite32, (x <ᶠ₃₂ y) ≡ not (y ≤ᶠ₃₂ x) = fun x y { axiom }
val f32_eq_leq : ∀x y∈float32, (x =?ᶠ₃₂ y) ≡ (x ≤ᶠ₃₂ y && y ≤ᶠ₃₂ x) = fun x y { axiom }

//// The format ///////////////////////////////////////////////////////////////

val signed_mul : ∀b∈bool, ∀m g∈nat, signed b (m *ₙ g) ≡ signed b m * g = fun b m g {
  mul_nat m g; if b { mul_opp_left m g } else { qed } }
val abs_signed : ∀b∈bool, ∀m∈nat, abs (signed b m) ≡ m = fun b m {
  abs_nat m; if b { abs_opp m } else { qed } }

// The value of a finite number is in the format,
val f32_number : ∀x∈finite32, number32⟨f32_value x⟩ = fun x {
  let p = f32_parts x; let m = to_nat p.mantissa; let e = to_nat p.exponent; let b = p.negative;
  f32_mantissa x; leq_nat p.mantissa 16777215u64; leq_nat p.exponent 253u64;
  signed_mul b m (pow2 e); abs_signed b m; use bounds32 {};
  { m = signed b m, e = e }
}

// and all the numbers of the format are values of finite numbers.
val f32_of_number : ∀n∈int, number32⟨n⟩ ⇒ ∃x, x∈(finite32 | f32_value x ≡ n) = fun n h {
  use bounds32 {}; let g = pow2 h.e;
  let m = machine_nat 16777215u64 (abs h.m) {}; let e = machine_nat 253u64 h.e {};
  leq_nat m 16777215u64; leq_nat e 253u64;
  let b : bool = not (non_negative h.m);
  f32_make_finite b m e; f32_make_value b m e;
  show signed b (abs h.m) ≡ h.m using {
    sign h.m; case h.m { Zero → qed | S[_] → qed | P[_] → qed } };
  signed_mul b (abs h.m) g;
  f32_make b m e
}

// The error of an addition is a number.
val f32_add_error : ∀x y∈finite32, f32_finite (x +ᶠ₃₂ y) ⇒
    number32⟨(f32_value x + f32_value y) - f32_value (x +ᶠ₃₂ y)⟩ = fun x y h {
  error_number (format32 {}) (f32_number x) (f32_number y) (f32_number (x +ᶠ₃₂ y)) (f32_add_nearest x y {}) }

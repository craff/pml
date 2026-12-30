// The exact values of the finite numbers of [float64], and the axioms about the operations.
//
// A finite number is a multiple of 2^-1074. With this unit, its value is a mathematical integer,
// so no real number is needed. The axioms are compared to the processor by
// tests/random_float_axioms.py.
include lib.bool
include lib.nat
include lib.float64
include lib.float64_parts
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
val largest64 : {} ⇒ nat = fun _ { to_nat 9007199254740991u64 }
val half64 : {} ⇒ nat = fun _ { to_nat 4503599627370496u64 }
val last64 : {} ⇒ nat = fun _ { to_nat 2045u64 }

val one_largest64 : {} ⇒ 1 ≤ₙ largest64 {} = fun _ {
  leq_nat 1u64 9007199254740991u64; to_nat_succ 1u64 {}; to_nat_zero; qed }
val double64 : {} ⇒ S[largest64 {}] ≡ half64 {} +ₙ half64 {} = fun _ {
  let h = 4503599627370496u64; u64_add_nat h h {}; to_nat_succ 9007199254740992u64 {}; qed }
val eight64 : {} ⇒ 8 ≤ₙ half64 {} = fun _ {
  let n = 8u64; leq_nat 8u64 4503599627370496u64;
  to_nat_succ 8u64 {}; to_nat_succ 7u64 {}; to_nat_succ 6u64 {}; to_nat_succ 5u64 {};
  to_nat_succ 4u64 {}; to_nat_succ 3u64 {}; to_nat_succ 2u64 {}; to_nat_succ 1u64 {}; to_nat_zero; qed }

val format64 : {} ⇒ format = fun _ {
  one_largest64 {}; double64 {}; eight64 {}; let b = largest64 {}; let h = half64 {}; let l = last64 {};
  { b = b, h = h, emax = l } }
val bounds64 : {} ⇒ { b : (format64 {}).b ≡ largest64 {} ; emax : (format64 {}).emax ≡ last64 {} } = fun _ {
  one_largest64 {}; double64 {}; eight64 {}; let b = largest64 {}; let h = half64 {}; let l = last64 {};
  { b = {}, emax = {} } }

type finite64 = ∃x, x∈(float64 | f64_finite x)
type number64⟨n⟩ = number⟨format64 {},n⟩

//// Axioms ///////////////////////////////////////////////////////////////////

val signed : bool ⇒ nat ⇒ int = fun negative n { if negative { opp n } else { n } }
val f64_value : float64 ⇒ int = fun x {
  let p = f64_parts x; signed p.negative (to_nat p.mantissa *ₙ pow2 (to_nat p.exponent)) }

val f64_mantissa : ∀x∈float64, u64_leq (f64_parts x).mantissa 9007199254740991u64 = fun x { axiom }

// All the numbers of the format are numbers of [float64].
type mantissa64 = ∃m, m∈(uint64 | u64_leq m 9007199254740991u64)
type exponent64 = ∃e, e∈(uint64 | u64_leq e 2045u64)
val f64_make_finite : ∀b∈bool, ∀m∈mantissa64, ∀e∈exponent64, f64_finite (f64_make b m e) =
  fun b m e { axiom }
val f64_make_value : ∀b∈bool, ∀m∈mantissa64, ∀e∈exponent64,
    f64_value (f64_make b m e) ≡ signed b (to_nat m *ₙ pow2 (to_nat e)) = fun b m e { axiom }

// The result of an addition is one of the nearest numbers, and nothing is said about the middle of
// two numbers.
val f64_add_nearest : ∀x y∈finite64, f64_finite (x +ᶠ y) ⇒
    nearest⟨format64 {},f64_value (x +ᶠ y),f64_value x + f64_value y⟩ = fun x y h z { axiom }

val fits64 : int ⇒ bool = fun t { let a = abs t; not (limit (format64 {}) ≤ₙ a +ₙ a) }
val f64_add_overflow : ∀x y∈finite64, f64_finite (x +ᶠ y) ≡ fits64 (f64_value x + f64_value y) =
  fun x y { axiom }

// An infinity or "not a number" never gives a finite sum.
val f64_add_left : ∀x y∈float64, f64_finite (x +ᶠ y) ⇒ f64_finite x = fun x y h { axiom }
val f64_add_right : ∀x y∈float64, f64_finite (x +ᶠ y) ⇒ f64_finite y = fun x y h { axiom }

val f64_opp_finite : ∀x∈finite64, f64_finite (f64_opp x) = fun x { axiom }
val f64_opp_value : ∀x∈finite64, f64_value (f64_opp x) ≡ opp (f64_value x) = fun x { axiom }
val f64_opp_operand : ∀x∈float64, f64_finite (f64_opp x) ⇒ f64_finite x = fun x h { axiom }
val f64_sub_opp : ∀x y∈float64, x -ᶠ y ≡ x +ᶠ f64_opp y = fun x y { axiom }

// The exact product of x and y is value x * value y / unit64, and the exact quotient is
// value x * unit64 / value y. These fractions are rounded like the sums. A number that is not finite
// never gives a finite product.
val unit64 : {} ⇒ nat = fun _ { pow2 (to_nat 1074u64) }
val fits_over64 : int ⇒ nat ⇒ bool = fun t d { let a = abs t; not (limit (format64 {}) *ₙ d ≤ₙ a +ₙ a) }

val f64_mul_nearest : ∀x y∈finite64, f64_finite (x *ᶠ y) ⇒
    nearest_over⟨format64 {},f64_value (x *ᶠ y),f64_value x * f64_value y,unit64 {}⟩ = fun x y h z { axiom }
val f64_mul_overflow : ∀x y∈finite64,
    f64_finite (x *ᶠ y) ≡ fits_over64 (f64_value x * f64_value y) (unit64 {}) = fun x y { axiom }
val f64_mul_left : ∀x y∈float64, f64_finite (x *ᶠ y) ⇒ f64_finite x = fun x y h { axiom }
val f64_mul_right : ∀x y∈float64, f64_finite (x *ᶠ y) ⇒ f64_finite y = fun x y h { axiom }

val f64_div_nearest : ∀x y∈finite64, f64_finite (x /ᶠ y) ⇒
    nearest_over⟨format64 {},f64_value (x /ᶠ y),f64_value x * unit64 {},f64_value y⟩ = fun x y h z { axiom }
val f64_div_overflow : ∀x y∈finite64,
    f64_finite (x /ᶠ y) ≡ fits_over64 (f64_value x * unit64 {}) (abs (f64_value y)) = fun x y { axiom }
val f64_div_left : ∀x y∈float64, f64_finite (x /ᶠ y) ⇒ f64_finite x = fun x y h { axiom }

// The comparisons are the ones of the values.
val f64_leq_value : ∀x y∈finite64, (x ≤ᶠ y) ≡ non_negative (f64_value y - f64_value x) = fun x y { axiom }
val f64_lt_leq : ∀x y∈finite64, (x <ᶠ y) ≡ not (y ≤ᶠ x) = fun x y { axiom }
val f64_eq_leq : ∀x y∈float64, (x =?ᶠ y) ≡ (x ≤ᶠ y && y ≤ᶠ x) = fun x y { axiom }

//// The format ///////////////////////////////////////////////////////////////

val signed_mul : ∀b∈bool, ∀m g∈nat, signed b (m *ₙ g) ≡ signed b m * g = fun b m g {
  mul_nat m g; if b { mul_opp_left m g } else { qed } }
val abs_signed : ∀b∈bool, ∀m∈nat, abs (signed b m) ≡ m = fun b m {
  abs_nat m; if b { abs_opp m } else { qed } }

// The value of a finite number is in the format,
val f64_number : ∀x∈finite64, number64⟨f64_value x⟩ = fun x {
  let p = f64_parts x; let m = to_nat p.mantissa; let e = to_nat p.exponent; let b = p.negative;
  f64_mantissa x; leq_nat p.mantissa 9007199254740991u64; leq_nat p.exponent 2045u64;
  signed_mul b m (pow2 e); abs_signed b m; use bounds64 {};
  { m = signed b m, e = e }
}

// and all the numbers of the format are values of finite numbers.
val f64_of_number : ∀n∈int, number64⟨n⟩ ⇒ ∃x, x∈(finite64 | f64_value x ≡ n) = fun n h {
  use bounds64 {}; let g = pow2 h.e;
  let m = machine_nat 9007199254740991u64 (abs h.m) {}; let e = machine_nat 2045u64 h.e {};
  leq_nat m 9007199254740991u64; leq_nat e 2045u64;
  let b : bool = not (non_negative h.m);
  f64_make_finite b m e; f64_make_value b m e;
  show signed b (abs h.m) ≡ h.m using {
    sign h.m; case h.m { Zero → qed | S[_] → qed | P[_] → qed } };
  signed_mul b (abs h.m) g;
  f64_make b m e
}

// The error of an addition is a number.
val f64_add_error : ∀x y∈finite64, f64_finite (x +ᶠ y) ⇒
    number64⟨(f64_value x + f64_value y) - f64_value (x +ᶠ y)⟩ = fun x y h {
  error_number (format64 {}) (f64_number x) (f64_number y) (f64_number (x +ᶠ y)) (f64_add_nearest x y {}) }

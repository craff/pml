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
val last64 : {} ⇒ nat = fun _ { to_nat 2045u64 }

val signed : bool ⇒ nat ⇒ int = fun negative n { if negative { opp n } else { n } }
val f64_value : float64 ⇒ int = fun x {
  let p = f64_parts x; signed p.negative (to_nat p.mantissa *ₙ pow2 (to_nat p.exponent)) }

val f64_mantissa : ∀x∈float64, u64_leq (f64_parts x).mantissa 9007199254740991u64 = fun x { axiom }

// All the numbers of the format are numbers of [float64].
val f64_make_finite : ∀b∈bool, ∀m e∈uint64, u64_leq m 9007199254740991u64 ⇒ u64_leq e 2045u64 ⇒
    f64_finite (f64_make b m e) = fun b m e h1 h2 { axiom }
val f64_make_value : ∀b∈bool, ∀m e∈uint64, u64_leq m 9007199254740991u64 ⇒ u64_leq e 2045u64 ⇒
    f64_value (f64_make b m e) ≡ signed b (to_nat m *ₙ pow2 (to_nat e)) = fun b m e h1 h2 { axiom }

// The result of an addition is one of the nearest numbers, and nothing is said about the middle of
// two numbers.
val f64_add_nearest : ∀x y∈float64, f64_finite x ⇒ f64_finite y ⇒ f64_finite (x +ᶠ y) ⇒
    nearest⟨largest64 {},last64 {},f64_value (x +ᶠ y),f64_value x + f64_value y⟩ =
  fun x y h1 h2 h3 z hz { let t = f64_value x + f64_value y;
    show abs (f64_value (x +ᶠ y) - t) ≤ₙ abs (z - t) using axiom }

val f64_opp_finite : ∀x∈float64, f64_finite x ⇒ f64_finite (f64_opp x) = fun x h { axiom }
val f64_opp_value : ∀x∈float64, f64_finite x ⇒ f64_value (f64_opp x) ≡ opp (f64_value x) =
  fun x h { axiom }
val f64_sub_opp : ∀x y∈float64, x -ᶠ y ≡ x +ᶠ f64_opp y = fun x y { axiom }

// The comparisons are the ones of the values.
val f64_leq_value : ∀x y∈float64, f64_finite x ⇒ f64_finite y ⇒
    (x ≤ᶠ y) ≡ non_negative (f64_value y - f64_value x) = fun x y h1 h2 { axiom }
val f64_lt_leq : ∀x y∈float64, f64_finite x ⇒ f64_finite y ⇒ (x <ᶠ y) ≡ not (y ≤ᶠ x) =
  fun x y h1 h2 { axiom }
val f64_eq_leq : ∀x y∈float64, (x =?ᶠ y) ≡ (x ≤ᶠ y && y ≤ᶠ x) = fun x y { axiom }

type number64⟨n⟩ = number⟨largest64 {},last64 {},n⟩

val one_largest64 : {} ⇒ 1 ≤ₙ largest64 {} = fun _ {
  leq_nat 1u64 9007199254740991u64; to_nat_succ 1u64 {}; to_nat_zero; qed }

val signed_mul : ∀b∈bool, ∀m g∈nat, signed b (m *ₙ g) ≡ signed b m * g = fun b m g {
  mul_nat m g; if b { mul_opp_left m g } else { qed } }
val abs_signed : ∀b∈bool, ∀m∈nat, abs (signed b m) ≡ m = fun b m {
  abs_nat m; if b { abs_opp m } else { qed } }

// The value of a finite number is in the format,
val f64_number : ∀x∈float64, f64_finite x ⇒ number64⟨f64_value x⟩ = fun x h {
  let p = f64_parts x; let m = to_nat p.mantissa; let e = to_nat p.exponent; let b = p.negative;
  f64_mantissa x; leq_nat p.mantissa 9007199254740991u64; leq_nat p.exponent 2045u64;
  signed_mul b m (pow2 e); abs_signed b m;
  make_number (largest64 {}) (last64 {}) (signed b m) e {} {}
}

// and all the numbers of the format are values of finite numbers.
type float_of64⟨n⟩ = ∃x, { x : x∈float64 ; finite : f64_finite x ; value : f64_value x ≡ n }
val f64_of_number : ∀n∈int, number64⟨n⟩ ⇒ float_of64⟨n⟩ = fun n h {
  use h.h; use h.he; use h.eq; let g = pow2 h.e;
  let m = machine_nat 9007199254740991u64 (abs h.m) {}; let e = machine_nat 2045u64 h.e {};
  leq_nat m 9007199254740991u64; leq_nat e 2045u64;
  let b : bool = not (non_negative h.m);
  let x = f64_make b m e;
  f64_make_finite b m e {} {}; f64_make_value b m e {} {};
  show signed b (abs h.m) ≡ h.m using {
    sign h.m; case h.m { Zero → qed | S[_] → qed | P[_] → qed } };
  signed_mul b (abs h.m) g;
  { x = x, finite = {}, value = {} }
}

// The error of an addition is a number.
val f64_add_error : ∀x y∈float64, f64_finite x ⇒ f64_finite y ⇒ f64_finite (x +ᶠ y) ⇒
    number64⟨(f64_value x + f64_value y) - f64_value (x +ᶠ y)⟩ = fun x y h1 h2 h3 {
  one_largest64 {};
  error_number (largest64 {}) (last64 {}) (f64_value x) (f64_value y) (f64_value (x +ᶠ y)) {}
    (f64_number x {}) (f64_number y {}) (f64_number (x +ᶠ y) {}) (f64_add_nearest x y {} {} {})
}

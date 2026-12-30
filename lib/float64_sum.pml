// The error of an addition of [float64], computed exactly: Fast2Sum and 2Sum.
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
include lib.two_sum
include lib.float64_exact

// The sum of the two fields is the exact sum of two numbers.
type sum64 = { sum : float64 ; error : float64 }
// If |x| ≥ |y| (Dekker).
val f64_fast_two_sum : float64 ⇒ float64 ⇒ sum64 = fun x y {
  let s = x +ᶠ y; let v = s -ᶠ x; { sum = s, error = y -ᶠ v } }
// Without condition (Knuth and Møller).
val f64_two_sum : float64 ⇒ float64 ⇒ sum64 = fun x y {
  let s = x +ᶠ y; let v = s -ᶠ x; let back = s -ᶠ v; { sum = s, error = (x -ᶠ back) +ᶠ (y -ᶠ v) } }

//// Exact operations /////////////////////////////////////////////////////////

type rounding64⟨s,t⟩ = rounding⟨format64 {},s,t⟩

// The result of an addition is a rounding.
val f64_add_rounding : ∀x y∈finite64, f64_finite (x +ᶠ y) ⇒
    rounding64⟨f64_value (x +ᶠ y),f64_value x + f64_value y⟩ = fun x y h {
  let t = f64_value x + f64_value y; let a = abs t; let l = limit (format64 {}); let d = a +ₙ a;
  f64_add_overflow x y;
  show d ≤ₙ l using {
    if l ≤ₙ d { ✂ } else { greater l d {}; leq_refl d; succ_leq d d {}; leq_trans d S[d] l {} {} } };
  { near = f64_add_nearest x y {}, bound = {} }
}
// A number of the format is not too large.
val number_fits64 : ∀n∈int, number64⟨n⟩ ⇒ fits64 n = fun n x {
  let f = format64 {}; let b = f.b; let l = f.emax; let g = pow2 l; let m = abs x.m; let a = abs n;
  value_scale x; pow2_grows x.e l {}; leq_mul m (pow2 x.e) b g {} {};
  let c = b *ₙ g; leq_add a a c c {} {}; let d = a +ₙ a; let r = c +ₙ c;
  if limit f ≤ₙ d {
    leq_trans (limit f) d r {} {};
    mul_dist_r b S[b] g; show S[b] *ₙ g ≡ g +ₙ c; add_assoc2 c g c; add_comm c g; add_assoc2 g c c;
    add_comm g r; add_n_zero r; cancel_add r g 0 {}; pow2_pos l; leq_trans 1 g 0 {} {}; ✂
  } else { qed }
}

type result64⟨x,n⟩ = { finite : f64_finite x ; value : f64_value x ≡ n }
// The addition is exact if the sum is in the format,
val f64_exact_add : ∀x y∈finite64, number64⟨f64_value x + f64_value y⟩ ⇒
    result64⟨x +ᶠ y,f64_value x + f64_value y⟩ = fun x y n {
  let t = f64_value x + f64_value y; number_fits64 t n; f64_add_overflow x y; let s = x +ᶠ y;
  let w = f64_value s; show w ≡ t using exact (format64 {}) w t (f64_add_nearest x y {}) n;
  { finite = {}, value = {} }
}
// and the subtraction too.
val f64_exact_sub : ∀x y∈finite64, number64⟨f64_value x - f64_value y⟩ ⇒
    result64⟨x -ᶠ y,f64_value x - f64_value y⟩ = fun x y n {
  let z = f64_opp y; f64_opp_finite y; f64_opp_value y; f64_sub_opp x y; f64_exact_add x z n }
val f64_sub_rounding : ∀x y∈finite64, f64_finite (x -ᶠ y) ⇒
    rounding64⟨f64_value (x -ᶠ y),f64_value x - f64_value y⟩ = fun x y h {
  let z = f64_opp y; f64_opp_finite y; f64_opp_value y; f64_sub_opp x y; f64_add_rounding x z {} }

//// The two theorems /////////////////////////////////////////////////////////

// [e] is the error of the addition of [x] and [y].
type exact_error64⟨x,y,e⟩ = result64⟨e,(f64_value x + f64_value y) - f64_value (x +ᶠ y)⟩

val f64_fast_two_sum_exact : ∀x y∈finite64, f64_finite (x +ᶠ y) ⇒
    abs (f64_value y) ≤ₙ abs (f64_value x) ⇒ exact_error64⟨x,y,(f64_fast_two_sum x y).error⟩ = fun x y hs h {
  let s = x +ᶠ y; let a = f64_value x; let c = f64_value y; let t = f64_value s; let v = s -ᶠ x;
  let d = fast_two_sum (format64 {}) (f64_number x) (f64_number y) (f64_number s) {} (f64_add_rounding x y {});
  let e = f64_exact_sub s x d;
  use e.finite; use e.value; sub_minus c t a;
  f64_exact_sub y v (f64_add_error x y {})
}

// The second operation could overflow, if |x| is the largest number.
val f64_two_sum_exact : ∀x y∈finite64, f64_finite (x +ᶠ y) ⇒ f64_finite ((x +ᶠ y) -ᶠ x) ⇒
    exact_error64⟨x,y,(f64_two_sum x y).error⟩ = fun x y hs hv {
  let s = x +ᶠ y; let v = s -ᶠ x; let a = f64_value x; let c = f64_value y; let t = f64_value s;
  let w = f64_value v;
  let r : two_steps⟨format64 {},a,c,t,w⟩ = { sum = f64_add_rounding x y {}, diff = f64_sub_rounding s x {} };
  let p : exact_parts⟨format64 {},a,c,t,w⟩ =
    two_sum (format64 {}) (f64_number x) (f64_number y) (f64_number s) (f64_number v) r;
  let back = s -ᶠ v; let e1 = f64_exact_sub s v p.back; use e1.finite; use e1.value;
  let left = x -ᶠ back; let e2 = f64_exact_sub x back p.left; use e2.finite; use e2.value;
  let right = y -ᶠ v; let e3 = f64_exact_sub y v p.right; use e3.finite; use e3.value;
  use p.total; f64_exact_add left right (f64_add_error x y {})
}

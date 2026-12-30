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

val format64 : {} ⇒ format⟨largest64 {},half64 {}⟩ = fun _ {
  one_largest64 {}; eight64 {}; double64 {};
  let b = largest64 {}; let h = half64 {};
  { b = b, h = h, one = {}, double = {}, big = {} }
}

type rounding64⟨s,t⟩ = rounding⟨largest64 {},last64 {},s,t⟩

// The result of an addition is a rounding.
val f64_add_rounding : ∀x y∈float64, f64_finite x ⇒ f64_finite y ⇒ f64_finite (x +ᶠ y) ⇒
    rounding64⟨f64_value (x +ᶠ y),f64_value x + f64_value y⟩ = fun x y h1 h2 h3 {
  let t = f64_value x + f64_value y; let a = abs t; let l = limit64 {}; let d = a +ₙ a;
  f64_add_overflow x y {} {};
  show d ≤ₙ l using {
    if l ≤ₙ d { ✂ } else { greater l d {}; leq_refl d; succ_leq d d {}; leq_trans d S[d] l {} {} } };
  { number = f64_number (x +ᶠ y) {}, near = f64_add_nearest x y {} {} {}, bound = {} }
}
// A number of the format is not too large.
val number_fits64 : ∀n∈int, number64⟨n⟩ ⇒ f64_fits n = fun n h {
  let b = largest64 {}; let l = last64 {}; let g = pow2 l; let m = abs h.m; let a = abs n;
  use h.h; use h.he; use h.eq; abs_scale h.m h.e; pow2_grows h.e l {}; leq_mul m (pow2 h.e) b g {} {};
  let c = b *ₙ g; leq_add a a c c {} {}; let d = a +ₙ a; let r = c +ₙ c;
  if limit64 {} ≤ₙ d {
    leq_trans (limit64 {}) d r {} {};
    mul_dist_r b S[b] g; show S[b] *ₙ g ≡ g +ₙ c; add_assoc2 c g c; add_comm c g; add_assoc2 g c c;
    add_comm g r; add_n_zero r; cancel_add r g 0 {}; pow2_pos l; leq_trans 1 g 0 {} {}; ✂
  } else { qed }
}

type result64⟨x,n⟩ = { finite : f64_finite x ; value : f64_value x ≡ n }
// The addition is exact if the sum is in the format,
val f64_exact_add : ∀x y∈float64, f64_finite x ⇒ f64_finite y ⇒
    number64⟨f64_value x + f64_value y⟩ ⇒ result64⟨x +ᶠ y,f64_value x + f64_value y⟩ = fun x y h1 h2 n {
  let t = f64_value x + f64_value y; let s = x +ᶠ y;
  number_fits64 t n; f64_add_overflow x y {} {};
  let r = f64_add_rounding x y {} {} {};
  let w = f64_value s; show w ≡ t using exact (largest64 {}) (last64 {}) w t r n; { finite = {}, value = {} }
}
// and the subtraction too.
val f64_exact_sub : ∀x y∈float64, f64_finite x ⇒ f64_finite y ⇒
    number64⟨f64_value x - f64_value y⟩ ⇒ result64⟨x -ᶠ y,f64_value x - f64_value y⟩ = fun x y h1 h2 n {
  let z = f64_opp y; f64_opp_finite y {}; f64_opp_value y {}; f64_sub_opp x y;
  f64_exact_add x z {} {} n }
val f64_sub_rounding : ∀x y∈float64, f64_finite x ⇒ f64_finite y ⇒ f64_finite (x -ᶠ y) ⇒
    rounding64⟨f64_value (x -ᶠ y),f64_value x - f64_value y⟩ = fun x y h1 h2 h3 {
  let z = f64_opp y; f64_opp_finite y {}; f64_opp_value y {}; f64_sub_opp x y;
  f64_add_rounding x z {} {} {} }

//// The two theorems /////////////////////////////////////////////////////////

val f64_fast_two_sum_exact : ∀x y∈float64, f64_finite x ⇒ f64_finite y ⇒ f64_finite (x +ᶠ y) ⇒
    abs (f64_value y) ≤ₙ abs (f64_value x) ⇒
    result64⟨(f64_fast_two_sum x y).error,(f64_value x + f64_value y) - f64_value (x +ᶠ y)⟩ =
  fun x y h1 h2 h3 h {
    let s = x +ᶠ y; let a = f64_value x; let c = f64_value y; let t = f64_value s;
    let r = f64_add_rounding x y {} {} {}; let v = s -ᶠ x;
    let d : number64⟨t - a⟩ =
      fast_two_sum (format64 {}) (last64 {}) a c t (f64_number x {}) (f64_number y {}) {} r;
    let e = f64_exact_sub s x {} {} d;
    use e.finite; use e.value; sub_minus c t a;
    f64_exact_sub y v {} {} (f64_add_error x y {} {} {})
  }

// The second operation could overflow, if |x| is the largest number.
val f64_two_sum_exact : ∀x y∈float64, f64_finite x ⇒ f64_finite y ⇒ f64_finite (x +ᶠ y) ⇒
    f64_finite ((x +ᶠ y) -ᶠ x) ⇒
    result64⟨(f64_two_sum x y).error,(f64_value x + f64_value y) - f64_value (x +ᶠ y)⟩ =
  fun x y h1 h2 h3 h4 {
    let s = x +ᶠ y; let v = s -ᶠ x; let a = f64_value x; let c = f64_value y; let t = f64_value s;
    let w = f64_value v;
    let p : exact_parts⟨largest64 {},last64 {},a,c,t,w⟩ = two_sum (format64 {}) (last64 {}) a c t w (f64_number x {}) (f64_number y {})
              (f64_add_rounding x y {} {} {}) (f64_sub_rounding s x {} {} {});
    let back = s -ᶠ v; let e1 = f64_exact_sub s v {} {} p.back; use e1.finite; use e1.value;
    let left = x -ᶠ back; let e2 = f64_exact_sub x back {} {} p.left; use e2.finite; use e2.value;
    let right = y -ᶠ v; let e3 = f64_exact_sub y v {} {} p.right; use e3.finite; use e3.value;
    use p.total; f64_exact_add left right {} {} (f64_add_error x y {} {} {})
  }

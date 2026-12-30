// The error of an addition of [float32], computed exactly: Fast2Sum and 2Sum.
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
include lib.two_sum
include lib.float32_exact

// The sum of the two fields is the exact sum of two numbers.
type sum32 = { sum : float32 ; error : float32 }
// If |x| ≥ |y| (Dekker).
val f32_fast_two_sum : float32 ⇒ float32 ⇒ sum32 = fun x y {
  let s = x +ᶠ₃₂ y; let v = s -ᶠ₃₂ x; { sum = s, error = y -ᶠ₃₂ v } }
// Without condition (Knuth and Møller).
val f32_two_sum : float32 ⇒ float32 ⇒ sum32 = fun x y {
  let s = x +ᶠ₃₂ y; let v = s -ᶠ₃₂ x; let back = s -ᶠ₃₂ v; { sum = s, error = (x -ᶠ₃₂ back) +ᶠ₃₂ (y -ᶠ₃₂ v) } }

//// Exact operations /////////////////////////////////////////////////////////

val format32 : {} ⇒ format⟨largest32 {},half32 {}⟩ = fun _ {
  one_largest32 {}; eight32 {}; double32 {};
  let b = largest32 {}; let h = half32 {};
  { b = b, h = h, one = {}, double = {}, big = {} }
}

type rounding32⟨s,t⟩ = rounding⟨largest32 {},last32 {},s,t⟩

// The result of an addition is a rounding.
val f32_add_rounding : ∀x y∈float32, f32_finite x ⇒ f32_finite y ⇒ f32_finite (x +ᶠ₃₂ y) ⇒
    rounding32⟨f32_value (x +ᶠ₃₂ y),f32_value x + f32_value y⟩ = fun x y h1 h2 h3 {
  let t = f32_value x + f32_value y; let a = abs t; let l = limit32 {}; let d = a +ₙ a;
  f32_add_overflow x y {} {};
  show d ≤ₙ l using {
    if l ≤ₙ d { ✂ } else { greater l d {}; leq_refl d; succ_leq d d {}; leq_trans d S[d] l {} {} } };
  { number = f32_number (x +ᶠ₃₂ y) {}, near = f32_add_nearest x y {} {} {}, bound = {} }
}
// A number of the format is not too large.
val number_fits32 : ∀n∈int, number32⟨n⟩ ⇒ f32_fits n = fun n h {
  let b = largest32 {}; let l = last32 {}; let g = pow2 l; let m = abs h.m; let a = abs n;
  use h.h; use h.he; use h.eq; abs_scale h.m h.e; pow2_grows h.e l {}; leq_mul m (pow2 h.e) b g {} {};
  let c = b *ₙ g; leq_add a a c c {} {}; let d = a +ₙ a; let r = c +ₙ c;
  if limit32 {} ≤ₙ d {
    leq_trans (limit32 {}) d r {} {};
    mul_dist_r b S[b] g; show S[b] *ₙ g ≡ g +ₙ c; add_assoc2 c g c; add_comm c g; add_assoc2 g c c;
    add_comm g r; add_n_zero r; cancel_add r g 0 {}; pow2_pos l; leq_trans 1 g 0 {} {}; ✂
  } else { qed }
}

type result32⟨x,n⟩ = { finite : f32_finite x ; value : f32_value x ≡ n }
// The addition is exact if the sum is in the format,
val f32_exact_add : ∀x y∈float32, f32_finite x ⇒ f32_finite y ⇒
    number32⟨f32_value x + f32_value y⟩ ⇒ result32⟨x +ᶠ₃₂ y,f32_value x + f32_value y⟩ = fun x y h1 h2 n {
  let t = f32_value x + f32_value y; let s = x +ᶠ₃₂ y;
  number_fits32 t n; f32_add_overflow x y {} {};
  let r = f32_add_rounding x y {} {} {};
  let w = f32_value s; show w ≡ t using exact (largest32 {}) (last32 {}) w t r n; { finite = {}, value = {} }
}
// and the subtraction too.
val f32_exact_sub : ∀x y∈float32, f32_finite x ⇒ f32_finite y ⇒
    number32⟨f32_value x - f32_value y⟩ ⇒ result32⟨x -ᶠ₃₂ y,f32_value x - f32_value y⟩ = fun x y h1 h2 n {
  let z = f32_opp y; f32_opp_finite y {}; f32_opp_value y {}; f32_sub_opp x y;
  f32_exact_add x z {} {} n }
val f32_sub_rounding : ∀x y∈float32, f32_finite x ⇒ f32_finite y ⇒ f32_finite (x -ᶠ₃₂ y) ⇒
    rounding32⟨f32_value (x -ᶠ₃₂ y),f32_value x - f32_value y⟩ = fun x y h1 h2 h3 {
  let z = f32_opp y; f32_opp_finite y {}; f32_opp_value y {}; f32_sub_opp x y;
  f32_add_rounding x z {} {} {} }

//// The two theorems /////////////////////////////////////////////////////////

val f32_fast_two_sum_exact : ∀x y∈float32, f32_finite x ⇒ f32_finite y ⇒ f32_finite (x +ᶠ₃₂ y) ⇒
    abs (f32_value y) ≤ₙ abs (f32_value x) ⇒
    result32⟨(f32_fast_two_sum x y).error,(f32_value x + f32_value y) - f32_value (x +ᶠ₃₂ y)⟩ =
  fun x y h1 h2 h3 h {
    let s = x +ᶠ₃₂ y; let a = f32_value x; let c = f32_value y; let t = f32_value s;
    let r = f32_add_rounding x y {} {} {}; let v = s -ᶠ₃₂ x;
    let d : number32⟨t - a⟩ =
      fast_two_sum (format32 {}) (last32 {}) a c t (f32_number x {}) (f32_number y {}) {} r;
    let e = f32_exact_sub s x {} {} d;
    use e.finite; use e.value; sub_minus c t a;
    f32_exact_sub y v {} {} (f32_add_error x y {} {} {})
  }

// The second operation could overflow, if |x| is the largest number.
val f32_two_sum_exact : ∀x y∈float32, f32_finite x ⇒ f32_finite y ⇒ f32_finite (x +ᶠ₃₂ y) ⇒
    f32_finite ((x +ᶠ₃₂ y) -ᶠ₃₂ x) ⇒
    result32⟨(f32_two_sum x y).error,(f32_value x + f32_value y) - f32_value (x +ᶠ₃₂ y)⟩ =
  fun x y h1 h2 h3 h4 {
    let s = x +ᶠ₃₂ y; let v = s -ᶠ₃₂ x; let a = f32_value x; let c = f32_value y; let t = f32_value s;
    let w = f32_value v;
    let p : exact_parts⟨largest32 {},last32 {},a,c,t,w⟩ = two_sum (format32 {}) (last32 {}) a c t w (f32_number x {}) (f32_number y {})
              (f32_add_rounding x y {} {} {}) (f32_sub_rounding s x {} {} {});
    let back = s -ᶠ₃₂ v; let e1 = f32_exact_sub s v {} {} p.back; use e1.finite; use e1.value;
    let left = x -ᶠ₃₂ back; let e2 = f32_exact_sub x back {} {} p.left; use e2.finite; use e2.value;
    let right = y -ᶠ₃₂ v; let e3 = f32_exact_sub y v {} {} p.right; use e3.finite; use e3.value;
    use p.total; f32_exact_add left right {} {} (f32_add_error x y {} {} {})
  }

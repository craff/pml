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

type rounding32⟨s,t⟩ = rounding⟨format32 {},s,t⟩

// The result of an addition is a rounding.
val f32_add_rounding : ∀x y∈finite32, f32_finite (x +ᶠ₃₂ y) ⇒
    rounding32⟨f32_value (x +ᶠ₃₂ y),f32_value x + f32_value y⟩ = fun x y h {
  let t = f32_value x + f32_value y; let a = abs t; let l = limit (format32 {}); let d = a +ₙ a;
  f32_add_overflow x y;
  show d ≤ₙ l using {
    if l ≤ₙ d { ✂ } else { greater l d {}; leq_refl d; succ_leq d d {}; leq_trans d S[d] l {} {} } };
  { near = f32_add_nearest x y {}, bound = {} }
}
// A number of the format is not too large.
val number_fits32 : ∀n∈int, number32⟨n⟩ ⇒ fits32 n = fun n x {
  let f = format32 {}; let b = f.b; let l = f.emax; let g = pow2 l; let m = abs x.m; let a = abs n;
  value_scale x; pow2_grows x.e l {}; leq_mul m (pow2 x.e) b g {} {};
  let c = b *ₙ g; leq_add a a c c {} {}; let d = a +ₙ a; let r = c +ₙ c;
  if limit f ≤ₙ d {
    leq_trans (limit f) d r {} {};
    mul_dist_r b S[b] g; show S[b] *ₙ g ≡ g +ₙ c; add_assoc2 c g c; add_comm c g; add_assoc2 g c c;
    add_comm g r; add_n_zero r; cancel_add r g 0 {}; pow2_pos l; leq_trans 1 g 0 {} {}; ✂
  } else { qed }
}

type result32⟨x,n⟩ = { finite : f32_finite x ; value : f32_value x ≡ n }
// The addition is exact if the sum is in the format,
val f32_exact_add : ∀x y∈finite32, number32⟨f32_value x + f32_value y⟩ ⇒
    result32⟨x +ᶠ₃₂ y,f32_value x + f32_value y⟩ = fun x y n {
  let t = f32_value x + f32_value y; number_fits32 t n; f32_add_overflow x y; let s = x +ᶠ₃₂ y;
  let w = f32_value s; show w ≡ t using exact (format32 {}) w t (f32_add_nearest x y {}) n;
  { finite = {}, value = {} }
}
// and the subtraction too.
val f32_exact_sub : ∀x y∈finite32, number32⟨f32_value x - f32_value y⟩ ⇒
    result32⟨x -ᶠ₃₂ y,f32_value x - f32_value y⟩ = fun x y n {
  let z = f32_opp y; f32_opp_finite y; f32_opp_value y; f32_sub_opp x y; f32_exact_add x z n }
val f32_sub_rounding : ∀x y∈finite32, f32_finite (x -ᶠ₃₂ y) ⇒
    rounding32⟨f32_value (x -ᶠ₃₂ y),f32_value x - f32_value y⟩ = fun x y h {
  let z = f32_opp y; f32_opp_finite y; f32_opp_value y; f32_sub_opp x y; f32_add_rounding x z {} }

//// The two theorems /////////////////////////////////////////////////////////

// [e] is the error of the addition of [x] and [y].
type exact_error32⟨x,y,e⟩ = result32⟨e,(f32_value x + f32_value y) - f32_value (x +ᶠ₃₂ y)⟩

val f32_fast_two_sum_exact : ∀x y∈finite32, f32_finite (x +ᶠ₃₂ y) ⇒
    abs (f32_value y) ≤ₙ abs (f32_value x) ⇒ exact_error32⟨x,y,(f32_fast_two_sum x y).error⟩ = fun x y hs h {
  let s = x +ᶠ₃₂ y; let a = f32_value x; let c = f32_value y; let t = f32_value s; let v = s -ᶠ₃₂ x;
  let d = fast_two_sum (format32 {}) (f32_number x) (f32_number y) (f32_number s) {} (f32_add_rounding x y {});
  let e = f32_exact_sub s x d;
  use e.finite; use e.value; sub_minus c t a;
  f32_exact_sub y v (f32_add_error x y {})
}

// The second operation could overflow, if |x| is the largest number.
val f32_two_sum_exact : ∀x y∈finite32, f32_finite (x +ᶠ₃₂ y) ⇒ f32_finite ((x +ᶠ₃₂ y) -ᶠ₃₂ x) ⇒
    exact_error32⟨x,y,(f32_two_sum x y).error⟩ = fun x y hs hv {
  let s = x +ᶠ₃₂ y; let v = s -ᶠ₃₂ x; let a = f32_value x; let c = f32_value y; let t = f32_value s;
  let w = f32_value v;
  let r : two_steps⟨format32 {},a,c,t,w⟩ = { sum = f32_add_rounding x y {}, diff = f32_sub_rounding s x {} };
  let p : exact_parts⟨format32 {},a,c,t,w⟩ =
    two_sum (format32 {}) (f32_number x) (f32_number y) (f32_number s) (f32_number v) r;
  let back = s -ᶠ₃₂ v; let e1 = f32_exact_sub s v p.back; use e1.finite; use e1.value;
  let left = x -ᶠ₃₂ back; let e2 = f32_exact_sub x back p.left; use e2.finite; use e2.value;
  let right = y -ᶠ₃₂ v; let e3 = f32_exact_sub y v p.right; use e3.finite; use e3.value;
  use p.total; f32_exact_add left right (f32_add_error x y {})
}

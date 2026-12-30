// Products of numbers of [float64]: the error of one product, and of a dot product.
include lib.bool
include lib.nat
include lib.float64
include lib.float64_parts
include lib.uint64
include lib.uint64_order
include lib.uint64_rec
include lib.vector
include lib.nat_proofs
include lib.int
include lib.int_proofs
include lib.int_ring
include lib.int_abs
include lib.float_format
include lib.two_sum
include lib.relative_error
include lib.sum_error
include lib.float64_exact
include lib.float64_sum
include lib.float64_sums

val bits64 : {} ⇒ nat = fun _ { S[largest64 {}] }

type fraction64⟨s:τ,t:τ,d:τ⟩ = fraction_rounding⟨largest64 {},last64 {},s,t,d⟩

val unit_pos64 : {} ⇒ 1 ≤ₙ unit64 {} = fun _ { pow2_pos (to_nat 1074u64) }
// There is no overflow.
val fits_bound : ∀t∈int, ∀d∈nat, f64_fits_over t d ⇒
    abs t +ₙ abs t ≤ₙ (largest64 {} +ₙ S[largest64 {}]) *ₙ (pow2 (last64 {}) *ₙ d) = fun t d h {
  let a = abs t; let b = largest64 {}; let l = (b +ₙ S[b]) *ₙ (pow2 (last64 {}) *ₙ d); let e = a +ₙ a;
  if l ≤ₙ e { ✂ } else { greater l e {}; leq_refl e; succ_leq e e {}; leq_trans e S[e] l {} {} } }

val f64_mul_rounding : ∀x y∈float64, f64_finite (x *ᶠ y) ⇒
    fraction64⟨f64_value (x *ᶠ y),f64_value x * f64_value y,unit64 {}⟩ = fun x y h {
  f64_mul_left x y {}; f64_mul_right x y {}; f64_mul_overflow x y {} {};
  let t = f64_value x * f64_value y; let u = unit64 {}; abs_nat u;
  { near = f64_mul_nearest x y {}, bound = fits_bound t u {} } }

// The error of a product is at most 2^-53 times the product, or 2^-1074.
val f64_mul_error : ∀x y∈float64, f64_finite (x *ᶠ y) ⇒
    bits64 {} *ₙ abs (f64_value (x *ᶠ y) * unit64 {} - f64_value x * f64_value y)
      ≤ₙ abs (f64_value x * f64_value y) +ₙ bits64 {} *ₙ unit64 {} = fun x y h {
  let u = unit64 {}; let t = f64_value x * f64_value y; let s = f64_value (x *ᶠ y); let n = bits64 {};
  unit_pos64 {}; abs_nat u; let r = abs (s * u - t); let a = abs t; let l = n *ₙ u;
  let e : small_error⟨largest64 {},t,u,r⟩ = rounding_error (format64 {}) (last64 {}) s t u {} (f64_mul_rounding x y {});
  case e {
    Relative → leq_add_r l a; leq_trans (n *ₙ r) a (a +ₙ l) {} {}; qed
    Small    → leq_add_l r r; leq_trans r (r +ₙ r) u {} {}; leq_refl n; leq_mul n r n u {} {};
               leq_add_l a l; leq_trans (n *ₙ r) l (a +ₙ l) {} {}; qed
  }
}

//// Dot product //////////////////////////////////////////////////////////////

val product64 : ∀n∈uint64, family64⟨n⟩ ⇒ family64⟨n⟩ ⇒ family64⟨n⟩ = fun n x y { fun i { x i *ᶠ y i } }
val f64_dot : ∀n∈uint64, family64⟨n⟩ ⇒ family64⟨n⟩ ⇒ float64 = fun n x y { f64_sum n (product64 n x y) }

// The exact products, and their absolute values.
val rec products : ∀n∈uint64, family64⟨n⟩ ⇒ family64⟨n⟩ ⇒ ∀o, ∀k∈sized64⟨o⟩, u64_leq k.int n ⇒ int =
  fun n x y k h {
    let i = k.int; let v = f64_value (x i) * f64_value (y i);
    case k { 0u64 → v | p + 1u64 → use pred_leq k.int n {} {}; v + products n x y p {} } }
val rec product_sizes : ∀n∈uint64, family64⟨n⟩ ⇒ family64⟨n⟩ ⇒ ∀o, ∀k∈sized64⟨o⟩, u64_leq k.int n ⇒ nat =
  fun n x y k h {
    let i = k.int; let v = abs (f64_value (x i) * f64_value (y i));
    case k { 0u64 → v | p + 1u64 → use pred_leq k.int n {} {}; v +ₙ product_sizes n x y p {} } }

val swap_middle : ∀a b c d∈nat, (a +ₙ b) +ₙ (c +ₙ d) ≡ (a +ₙ c) +ₙ (b +ₙ d) = fun a b c d {
  add_assoc2 a b (c +ₙ d); add_assoc2 b c d; add_comm b c; add_assoc2 c b d; add_assoc2 a c (b +ₙ d); qed }
val sub_sum : ∀a b c d∈int, (a - c) + (b - d) ≡ (a + b) - (c + d) = fun a b c d {
  let c2 = opp c; let d2 = opp d; add_associative a c2 (b + d2); add_associative c2 b d2; add_commutative c2 b;
  add_associative b c2 d2; add_opp_opp c d; add_associative a b (c2 + d2); qed }

// The sum of the errors of m products is [r]. The computed products have the sum v, and a for their
// absolute values. The exact ones have the sum t, and q for their absolute values.
type product_errors⟨m:τ,v:τ,a:τ,t:τ,q:τ⟩ = ∃r, { r : r∈nat ; dist : abs (v * unit64 {} - t) ≤ₙ r
  ; size : a *ₙ unit64 {} ≤ₙ q +ₙ r ; bound : bits64 {} *ₙ r ≤ₙ q +ₙ m *ₙ (bits64 {} *ₙ unit64 {}) }

val one_product : ∀x y∈float64, f64_finite (x *ᶠ y) ⇒ product_errors⟨1,f64_value (x *ᶠ y),
    abs (f64_value (x *ᶠ y)),f64_value x * f64_value y,abs (f64_value x * f64_value y)⟩ = fun x y h {
  let u = unit64 {}; let v = f64_value (x *ᶠ y); let t = f64_value x * f64_value y; let r = abs (v * u - t);
  f64_mul_error x y {}; mul_one_n (bits64 {} *ₙ u); leq_refl r;
  triangle (v * u) t Zero; sub_zero_right (v * u); sub_zero_right t; abs_mul v u; abs_nat u; add_comm r (abs t);
  { r = r, dist = {}, size = {}, bound = {} }
}
val more_products : ∀m a1 q1 a2 q2∈nat, ∀v1 t1 v2 t2∈int, product_errors⟨1,v1,a1,t1,q1⟩ ⇒
    product_errors⟨m,v2,a2,t2,q2⟩ ⇒ product_errors⟨S[m],v1 + v2,a1 +ₙ a2,t1 + t2,q1 +ₙ q2⟩ =
  fun m a1 q1 a2 q2 v1 t1 v2 t2 e f {
    let u = unit64 {}; let n = bits64 {}; let l = n *ₙ u; let r1 = e.r; let r2 = f.r; let r = r1 +ₙ r2;
    use e.dist; use e.size; use e.bound; use f.dist; use f.size; use f.bound;
    mul_dist_right v1 v2 u; let x1 = v1 * u; let x2 = v2 * u; sub_sum x1 x2 t1 t2;
    abs_add (x1 - t1) (x2 - t2); leq_add (abs (x1 - t1)) (abs (x2 - t2)) r1 r2 {} {};
    leq_trans (abs ((x1 + x2) - (t1 + t2))) (abs (x1 - t1) +ₙ abs (x2 - t2)) r {} {};
    mul_dist_r a1 a2 u; leq_add (a1 *ₙ u) (a2 *ₙ u) (q1 +ₙ r1) (q2 +ₙ r2) {} {}; swap_middle q1 r1 q2 r2;
    mul_dist_l n r1 r2; leq_add (n *ₙ r1) (n *ₙ r2) (q1 +ₙ 1 *ₙ l) (q2 +ₙ m *ₙ l) {} {};
    swap_middle q1 (1 *ₙ l) q2 (m *ₙ l); mul_dist_r 1 m l;
    { r = r, dist = {}, size = {}, bound = {} }
  }

val rec dot_errors : ∀n∈uint64, ∀x y∈family64⟨n⟩, ∀o, ∀k∈sized64⟨o⟩, ∀h∈u64_leq k.int n, ∀acc∈float64,
    f64_finite (f64_sum_from n (product64 n x y) k h acc) ⇒
    product_errors⟨S[to_nat k.int],values n (product64 n x y) k h,sizes n (product64 n x y) k h,
                   products n x y k h,product_sizes n x y k h⟩ = fun n x y k h acc hf {
  let p = product64 n x y; let i = k.int; let a = x i; let b = y i; let v = a *ᶠ b; sum_finite n p k h acc {};
  show p i ≡ v; f64_add_right acc v {}; let e = one_product a b {}; let s = acc +ᶠ v; to_nat_zero;
  case k {
    0u64     → eq_zero64 i {}; e
    l + 1u64 →
      use pred_leq i n {} {}; use dec64 i {}; let f = dot_errors n x y l {} s {};
      let m = S[to_nat l.int]; let w = f64_value v; let t = f64_value a * f64_value b;
      let vs = values n p l {}; let as = sizes n p l {}; let ts = products n x y l {}; let qs = product_sizes n x y l {};
      more_products m (abs w) (abs t) as qs w t vs ts e f
  }
}

// The exact dot product, and the sum of the absolute values, in the unit of the products.
val exact_dot : ∀n∈uint64, family64⟨n⟩ ⇒ family64⟨n⟩ ⇒ int = fun n x y {
  use leq_refl64 n; products n x y (sized n) {} }
val absolute_dot : ∀n∈uint64, family64⟨n⟩ ⇒ family64⟨n⟩ ⇒ nat = fun n x y {
  use leq_refl64 n; product_sizes n x y (sized n) {} }

// The error of [s] for m products of exact sum [t], where [q] is the sum of the absolute values. With
// u = 2^-53, it is at most ((m + 1) * u + m * u^2) * q, and a term for the smallest numbers.
type dot_error⟨m:τ,s:τ,t:τ,q:τ⟩ = ∃r, { r : r∈nat
  ; main : bits64 {} *ₙ abs (s * unit64 {} - t) ≤ₙ m *ₙ (q +ₙ r) +ₙ (q +ₙ m *ₙ (bits64 {} *ₙ unit64 {}))
  ; second : bits64 {} *ₙ r ≤ₙ q +ₙ m *ₙ (bits64 {} *ₙ unit64 {}) }

val f64_dot_error : ∀n∈uint64, ∀x y∈family64⟨n⟩, f64_finite (f64_dot n x y) ⇒
    dot_error⟨S[to_nat n],f64_value (f64_dot n x y),exact_dot n x y,absolute_dot n x y⟩ = fun n x y h {
  use leq_refl64 n; let p = product64 n x y; let k = sized n; let b = bits64 {}; let u = unit64 {};
  let e = dot_errors n x y k {} 0f64 {}; f64_sum_error n p {};
  let s = f64_value (f64_dot n x y); let v = exact_sum n p; let a = absolute_sum n p;
  let t = exact_dot n x y; let q = absolute_dot n x y; let m = S[to_nat n]; let r = e.r;
  use e.dist; use e.size; use e.bound;
  // |s * u - t| ≤ |s - v| * u + r
  let d = abs (s - v); sub_mul s v u; abs_mul (s - v) u; abs_nat u; triangle (s * u) (v * u) t;
  let c = d *ₙ u; leq_refl c; leq_add c (abs (v * u - t)) c r {} {};
  let g = abs (s * u - t); leq_trans g (c +ₙ abs (v * u - t)) (c +ₙ r) {} {};
  leq_refl b; leq_mul b g b (c +ₙ r) {} {}; mul_dist_l b c r;
  // the error of the sum
  mul_assoc b d u; leq_refl u; leq_mul (b *ₙ d) u (m *ₙ a) u {} {}; mul_assoc m a u;
  leq_refl m; leq_mul m (a *ₙ u) m (q +ₙ r) {} {};
  leq_trans (b *ₙ c) (m *ₙ (a *ₙ u)) (m *ₙ (q +ₙ r)) {} {};
  let l = q +ₙ m *ₙ (b *ₙ u); leq_add (b *ₙ c) (b *ₙ r) (m *ₙ (q +ₙ r)) l {} {};
  leq_trans (b *ₙ g) (b *ₙ c +ₙ b *ₙ r) (m *ₙ (q +ₙ r) +ₙ l) {} {};
  { r = r, main = {}, second = {} }
}

// If no product is negative, there is no cancellation: this bounds the relative error.
val rec positive_products : ∀n∈uint64, ∀x y∈family64⟨n⟩,
    (∀i∈upto⟨n⟩, abs (f64_value (x i) * f64_value (y i)) ≡ f64_value (x i) * f64_value (y i)) ⇒
    ∀o, ∀k∈sized64⟨o⟩, ∀h∈u64_leq k.int n, products n x y k h ≡ product_sizes n x y k h = fun n x y f k h {
  let i = k.int; f i; let a = x i; let b = y i; let v = f64_value a * f64_value b;
  case k {
    0u64     → qed
    p + 1u64 → use pred_leq i n {} {}; positive_products n x y f p {}; add_nat (abs v) (product_sizes n x y p {}); qed
  }
}
val positive_dot : ∀n∈uint64, ∀x y∈family64⟨n⟩,
    (∀i∈upto⟨n⟩, abs (f64_value (x i) * f64_value (y i)) ≡ f64_value (x i) * f64_value (y i)) ⇒
    exact_dot n x y ≡ absolute_dot n x y = fun n x y f {
  use leq_refl64 n; positive_products n x y f (sized n) {} }

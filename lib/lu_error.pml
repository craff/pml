// The error of the LU decomposition of lib/lu.pml: the product of the two computed matrices is close to
// the initial one (backward error, see N. J. Higham, Accuracy and stability of numerical algorithms).
include lib.bool
include lib.nat
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.vector
include lib.matrix
include lib.matrix_laws
include lib.float64
include lib.lu
include lib.lu_cells
include lib.float64_parts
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
include lib.float64_products

// The exact value of c i 0 * c 0 j + ... + c i (p-1) * c (p-1) j, and the same for the absolute values.
val rec lu_products : ∀n∈uint64, cells⟨n⟩ ⇒ upto⟨n⟩ ⇒ upto⟨n⟩ ⇒ ∀o, ∀p∈sized64⟨o⟩, u64_leq p.int n ⇒ int =
  fun n c i j p h {
    case p { 0u64 → Zero
           | q + 1u64 → use pred_leq p.int n {} {}; let k = q.int;
                        f64_value (c i k) * f64_value (c k j) + lu_products n c i j q {} } }
val rec lu_sizes : ∀n∈uint64, cells⟨n⟩ ⇒ upto⟨n⟩ ⇒ upto⟨n⟩ ⇒ ∀o, ∀p∈sized64⟨o⟩, u64_leq p.int n ⇒ nat =
  fun n c i j p h {
    case p { 0u64 → 0
           | q + 1u64 → use pred_leq p.int n {} {}; let k = q.int;
                        abs (f64_value (c i k) * f64_value (c k j)) +ₙ lu_sizes n c i j q {} } }

val lu_sums : ∀n∈uint64, cells⟨n⟩ ⇒ upto⟨n⟩ ⇒ upto⟨n⟩ ⇒ ∀o, ∀p∈sized64⟨o⟩, u64_leq p.int n ⇒ sums =
  fun n c i j p h {
    { count = to_nat p.int, total = lu_products n c i j p {}, size = lu_sizes n c i j p {} } }

// What remains of [a] without the sum [k].
val remove_sum : int ⇒ sums ⇒ sums = fun a k {
  { count = k.count, total = a - k.total, size = abs a +ₙ k.size } }
// [v] is the result when the products are subtracted from [a]. The computed products have the sum [k]
// and the exact ones have the sum [p].
type reduced_error⟨p:τ,v:τ,a:τ⟩ = ∃k e, { k : k∈(sums | k.count ≡ p.count) ; e : e∈nat
  ; state : sum_state64⟨remove_sum a k,v,e⟩ ; products : product_errors⟨k,p⟩ }

val no_error : ∀a∈int, reduced_error⟨no_term,a,a⟩ = fun a {
  let g = 0; let b = abs a; let u = unit64 {}; let l = bits64 {} *ₙ u; mul_n_zero (bits64 {});
  sub_zero_right a; add_n_zero b; leq_refl b; let state = exact_state a b {};
  let products : product_errors⟨no_term,no_term⟩ = { r = g, dist = {}, size = {}, bound = {} };
  { k = no_term, e = g, state = state, products = products } }

val move_sub : ∀a f w∈int, (a - f) + opp w ≡ a - (w + f) = fun a f w {
  add_associative a (opp f) (opp w); add_opp_opp f w; add_commutative f w; qed }

val one_step : ∀p∈sums, ∀v x y∈float64, ∀a∈int, f64_finite (v -ᶠ x *ᶠ y) ⇒ reduced_error⟨p,f64_value v,a⟩ ⇒
    reduced_error⟨add_sums (one_term (f64_value x * f64_value y)) p,f64_value (v -ᶠ x *ᶠ y),a⟩ =
  fun p v x y a h r {
    let l = x *ᶠ y; let z = f64_opp l; f64_sub_opp v l; f64_sub_right v l {}; f64_opp_finite l; f64_opp_value l;
    let w = f64_value l; let aw = abs w; let k = r.k; let f = k.total; let g = k.size; let b = abs a; abs_opp w;
    let u = f64_value x * f64_value y; let au = abs u; let t2 = u + p.total; let q2 = au +ₙ p.size;
    let c1 = a - f; let c2 = b +ₙ g; let before = remove_sum a k;
    let s = f64_sum_step before v z {} { e = r.e, state = r.state };
    let pr = one_product x y {}; let prs = more_products (one_term w) (one_term u) k p pr r.products;
    move_sub a f w; add_assoc2 b g aw; add_comm g aw;
    let f2 = w + f; let g2 = aw +ₙ g; let k2 = add_sums (one_term w) k;
    let c3 = a - f2; let c4 = b +ₙ g2; show add_term before (opp w) ≡ remove_sum a k2;
    { k = k2, e = s.e, state = s.state, products = prs }
  }

val rec all_steps : ∀n∈uint64, ∀a c∈cells⟨n⟩, ∀i j∈upto⟨n⟩, ∀o, ∀p∈sized64⟨o⟩, u64_leq p.int n ⇒
    f64_finite (reduced n a c i j p {}) ⇒
    reduced_error⟨lu_sums n c i j p {},f64_value (reduced n a c i j p {}),f64_value (a i j)⟩ =
  fun n a c i j p h hf {
    let m = p.int; to_nat_zero;
    case p {
      0u64     → eq_zero64 m {}; no_error (f64_value (a i j))
      q + 1u64 →
        use pred_leq m n {} {}; use dec64 m {}; let k = q.int; let x = c i k; let y = c k j;
        let v = reduced n a c i j q {}; let l = x *ᶠ y; f64_sub_left v l {};
        let t = lu_products n c i j q {}; let s = lu_sizes n c i j q {}; let u = f64_value x * f64_value y;
        let au = abs u; let t2 = u + t; let s2 = au +ₙ s; let p1 = lu_sums n c i j q {};
        show lu_sums n c i j p {} ≡ add_sums (one_term u) p1;
        one_step p1 v x y (f64_value (a i j)) {} (all_steps n a c i j q {} {})
    }
  }

//// The two parts of the result /////////////////////////////////////////////

// The size of [a] and of the products [p], where the errors of the products are [r].
val weight : int ⇒ sums ⇒ nat ⇒ nat = fun a p r { abs a *ₙ unit64 {} +ₙ (p.size +ₙ r) }

// The exact value of [a] is close to the sum of the products [p] and of the result [v]. The distance is at
// most 2^-53 times this bound. The unit is the one of the products.
val upper_bound : int ⇒ sums ⇒ nat ⇒ nat = fun a p r { p.count *ₙ weight a p r +ₙ product_bound p }
type upper_error⟨p:τ,v:τ,a:τ⟩ = ∃r, { r : r∈nat ; second : bits64 {} *ₙ r ≤ₙ product_bound p
  ; main : bits64 {} *ₙ abs ((a * unit64 {} - p.total) - v * unit64 {}) ≤ₙ upper_bound a p r }

val split_distance : ∀x y z t∈int, (x - t) - z ≡ ((x - y) - z) + (y - t) = fun x y z t {
  let z2 = opp z; let t2 = opp t; let y2 = opp y; let k = x + y2;
  add_associative k z2 (y + t2); add_commutative z2 (y + t2); add_associative k (y + t2) z2;
  add_associative x y2 (y + t2); add_associative y2 y t2; add_commutative y2 y; add_inv y; qed }

val reduced_upper : ∀p∈sums, ∀v a∈int, ∀h∈reduced_error⟨p,v,a⟩,
    ∃e, e∈(upper_error⟨p,v,a⟩ | e.r ≡ h.products.r) = fun p v a h {
  let m = p.count; let q = p.size; let t = p.total;
  let b = bits64 {}; let u = unit64 {}; let st = h.state; let pr = h.products; let n = h.k; let f = n.total; let g = n.size;
  let e = h.e; let k = a - f; let aa = abs a; let o = aa +ₙ g; use bounds64 {};
  use st.error; use st.bound; let r = pr.r; use pr.dist; use pr.size; use pr.bound; abs_nat u; leq_refl u; leq_refl b;
  let x = a * u; let y = f * u; let z = v * u;
  // (a * u - t) - v * u = ((a - f) - v) * u + (f * u - t)
  sub_mul a f u; sub_mul k v u; split_distance x y z t; abs_sub k v; abs_mul (k - v) u;
  let d = abs (v - k); leq_mul d u e u {} {}; let c = e *ₙ u;
  let s = abs ((x - t) - z); abs_add ((k - v) * u) (y - t); leq_add (d *ₙ u) (abs (y - t)) c r {} {};
  leq_trans s (d *ₙ u +ₙ abs (y - t)) (c +ₙ r) {} {};
  leq_mul b s b (c +ₙ r) {} {}; mul_dist_l b c r;
  mul_assoc b e u; leq_mul (b *ₙ e) u (m *ₙ o) u {} {}; mul_assoc m o u; mul_dist_r aa g u;
  let au = aa *ₙ u; leq_refl au; leq_add au (g *ₙ u) au (q +ₙ r) {} {}; leq_refl m;
  let w = au +ₙ (q +ₙ r); leq_mul m (o *ₙ u) m w {} {};
  leq_trans (b *ₙ c) (m *ₙ (o *ₙ u)) (m *ₙ w) {} {};
  let l = q +ₙ m *ₙ (b *ₙ u); leq_add (b *ₙ c) (b *ₙ r) (m *ₙ w) l {} {};
  leq_trans (b *ₙ s) (b *ₙ c +ₙ b *ₙ r) (m *ₙ w +ₙ l) {} {};
  { r = r, second = {}, main = {} }
}

val f64_div_rounding : ∀x∈float64, ∀y∈finite64, f64_finite (x /ᶠ y) ⇒
    fraction64⟨f64_value (x /ᶠ y),f64_value x * unit64 {},f64_value y⟩ = fun x y h {
  f64_div_left x y {}; f64_div_overflow x y; let t = f64_value x * unit64 {}; let d = abs (f64_value y);
  { near = f64_div_nearest x y {}, bound = fits_bound t d {} } }
// Nothing is divided by 0 if the result is finite.
val f64_divisor : ∀x∈float64, ∀y∈finite64, f64_finite (x /ᶠ y) ⇒ 1 ≤ₙ abs (f64_value y) = fun x y h {
  f64_div_left x y {}; f64_div_overflow x y; let t = f64_value x * unit64 {}; let d = abs (f64_value y);
  case d {
    Zero → let l = limit (format64 {}); mul_n_zero l; let a = abs t; let e = a +ₙ a; zero_leq e;
           show fits_over64 t d ≡ false; ✂
    S[p] → zero_leq p; qed
  }
}
val f64_div_error : ∀x∈float64, ∀y∈finite64, f64_finite (x /ᶠ y) ⇒
    bits64 {} *ₙ abs (f64_value (x /ᶠ y) * f64_value y - f64_value x * unit64 {})
      ≤ₙ abs (f64_value x) *ₙ unit64 {} +ₙ bits64 {} *ₙ abs (f64_value y) = fun x y h {
  let u = unit64 {}; let w = f64_value y; let vx = f64_value x; let t = vx * u; let s = f64_value (x /ᶠ y);
  let n = bits64 {}; f64_divisor x y {}; use bounds64 {}; abs_mul vx u; abs_nat u;
  let r = abs (s * w - t); let a = abs t; let d = abs w; let l = n *ₙ d;
  let e : small_error⟨largest64 {},t,d,r⟩ =
    rounding_error (format64 {}) s t w {} (f64_div_rounding x y {});
  case e {
    Relative → leq_add_r l a; leq_trans (n *ₙ r) a (a +ₙ l) {} {}; qed
    Small    → leq_add_l r r; leq_trans r (r +ₙ r) d {} {}; leq_refl n; leq_mul n r n d {} {};
               leq_add_l a l; leq_trans (n *ₙ r) l (a +ₙ l) {} {}; qed
  }
}

// The same for a factor [c], which is multiplied by the diagonal element [d]. There is one more error [s]
// before the division, and the one of the division.
type lower_error⟨p:τ,c:τ,d:τ,a:τ⟩ = ∃r s, { r : r∈nat ; s : s∈nat
  ; main : bits64 {} *ₙ abs ((a * unit64 {} - p.total) - c * d)
             ≤ₙ upper_bound a p r +ₙ ((weight a p r +ₙ s) +ₙ bits64 {} *ₙ abs d)
  ; second : bits64 {} *ₙ r ≤ₙ product_bound p
  ; third : bits64 {} *ₙ s ≤ₙ p.count *ₙ weight a p r }

// The size of the number which is divided.
val divided_size : ∀p∈sums, ∀v a∈int, ∀h∈reduced_error⟨p,v,a⟩,
    abs v *ₙ unit64 {} ≤ₙ weight a p h.products.r +ₙ h.e *ₙ unit64 {} = fun p v a h {
  let u = unit64 {}; let st = h.state; let pr = h.products; let e = h.e; let n = h.k; let g = n.size; let f = n.total;
  let r = pr.r; let q = p.size; let k = a - f; let aa = abs a; let o = aa +ₙ g;
  use st.error; use st.size; use pr.size; let au = aa *ₙ u; leq_refl u;
  let av = abs v; triangle v k Zero; sub_zero_right v; sub_zero_right k;
  leq_add (abs (v - k)) (abs k) e o {} {}; leq_trans av (abs (v - k) +ₙ abs k) (e +ₙ o) {} {};
  leq_mul av u (e +ₙ o) u {} {}; mul_dist_r e o u; mul_dist_r aa g u; leq_refl au;
  let s = e *ₙ u; leq_refl s; let w = au +ₙ (q +ₙ r);
  leq_add au (g *ₙ u) au (q +ₙ r) {} {}; leq_add s (o *ₙ u) s w {} {}; add_comm s w;
  leq_trans (av *ₙ u) (s +ₙ o *ₙ u) (w +ₙ s) {} {}
}
val subtraction_errors : ∀p∈sums, ∀v a∈int, ∀h∈reduced_error⟨p,v,a⟩,
    bits64 {} *ₙ (h.e *ₙ unit64 {}) ≤ₙ p.count *ₙ weight a p h.products.r = fun p v a h {
  let b = bits64 {}; let u = unit64 {}; let st = h.state; let pr = h.products; let e = h.e; let n = h.k;
  let g = n.size; let f = n.total; let r = pr.r; let q = p.size; let m = p.count; use bounds64 {};
  let k = a - f; let aa = abs a; let o = aa +ₙ g;
  use st.bound; use pr.size; let au = aa *ₙ u; leq_refl u; leq_refl au; leq_refl m;
  let w = au +ₙ (q +ₙ r); mul_dist_r aa g u; leq_add au (g *ₙ u) au (q +ₙ r) {} {};
  mul_assoc b e u; leq_mul (b *ₙ e) u (m *ₙ o) u {} {}; mul_assoc m o u; leq_mul m (o *ₙ u) m w {} {};
  leq_trans (b *ₙ (e *ₙ u)) (m *ₙ (o *ₙ u)) (m *ₙ w) {} {}
}
val two_errors : ∀b m1 m2∈nat, ∀x y z∈int, b *ₙ abs (x - y) ≤ₙ m1 ⇒ b *ₙ abs (z - y) ≤ₙ m2 ⇒
    b *ₙ abs (x - z) ≤ₙ m1 +ₙ m2 = fun b m1 m2 x y z h1 h2 {
  triangle x y z; abs_sub y z; let e1 = abs (x - y); let e2 = abs (z - y); let e3 = abs (x - z); leq_refl b;
  leq_mul b e3 b (e1 +ₙ e2) {} {}; mul_dist_l b e1 e2; leq_add (b *ₙ e1) (b *ₙ e2) m1 m2 {} {};
  leq_trans (b *ₙ e3) (b *ₙ e1 +ₙ b *ₙ e2) (m1 +ₙ m2) {} {} }

val reduced_lower : ∀p∈sums, ∀x∈float64, ∀y∈finite64, ∀a∈int, f64_finite (x /ᶠ y) ⇒
    reduced_error⟨p,f64_value x,a⟩ ⇒ lower_error⟨p,f64_value (x /ᶠ y),f64_value y,a⟩ = fun p x y a hf h {
  let v = f64_value x; let d = f64_value y; let c = f64_value (x /ᶠ y); let b = bits64 {}; let u = unit64 {};
  let t = p.total; let r = h.products.r; let s = h.e *ₙ u; let w = weight a p r; let l = b *ₙ abs d;
  let k1 = b *ₙ abs (c * d - v * u); let k2 = (w +ₙ s) +ₙ l;
  show k1 ≤ₙ k2 using {
    f64_div_error x y {}; divided_size p v a h; leq_refl l; let z = abs v *ₙ u;
    leq_add z l (w +ₙ s) l {} {}; leq_trans k1 (z +ₙ l) k2 {} {} };
  let m1 = upper_bound a p r; let up = reduced_upper p v a h; use up.main; use up.second;
  two_errors b m1 k2 (a * u - t) (v * u) (c * d) {} {};
  subtraction_errors p v a h;
  { r = r, s = s, main = {}, second = {}, third = {} }
}

//// The theorem //////////////////////////////////////////////////////////////

// The numbers computed by the program, for the row [i] and the column [j] of the matrix [t].
val lu_upper_error : ∀d n∈uint64, ∀t∈square⟨float64,n⟩, ∀i j∈upto⟨n⟩, u64_lt j i ≡ false ⇒
    f64_finite (lu_result d n t i j) ⇒
    upper_error⟨lu_sums n (lu_result d n t) i j (sized i) {},f64_value (lu_result d n t i j),
                f64_value (get_cell n t i j)⟩ = fun d n t i j h hf {
  let r = lu d n t; let a = get_cell n t; let c = lu_result d n t; lu_cells d n t i j; let k = sized i;
  let x = reduced n a c i j k {}; show c i j ≡ x;
  reduced_upper (lu_sums n c i j k {}) (f64_value x) (f64_value (a i j)) (all_steps n a c i j k {} {})
}
val lu_lower_error : ∀d n∈uint64, ∀t∈square⟨float64,n⟩, ∀i j∈upto⟨n⟩, u64_lt j i ⇒
    f64_finite (lu_result d n t j j) ⇒ f64_finite (lu_result d n t i j) ⇒
    lower_error⟨lu_sums n (lu_result d n t) i j (sized j) {},f64_value (lu_result d n t i j),
                f64_value (lu_result d n t j j),f64_value (get_cell n t i j)⟩ = fun d n t i j h hd hf {
  let r = lu d n t; let a = get_cell n t; let c = lu_result d n t; lu_cells d n t i j; let k = sized j;
  let x = reduced n a c i j k {}; let y = c j j; show c i j ≡ x /ᶠ y; f64_div_left x y {};
  reduced_lower (lu_sums n c i j k {}) x y (f64_value (a i j)) {} (all_steps n a c i j k {} {})
}

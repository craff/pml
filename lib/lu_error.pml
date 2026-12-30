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

// After [m] products and subtractions from [a]: [v] is the result, [t] the sum of the exact products and
// [q] of their absolute values. The sum of the computed products is [f], and [g] for the absolute values.
type reduced_error⟨m:τ,v:τ,a:τ,t:τ,q:τ⟩ = ∃f g e, { f : f∈int ; g : g∈nat ; e : e∈nat
  ; state : sum_state64⟨m,v,a - f,e,abs a +ₙ g⟩ ; products : product_errors⟨m,f,g,t,q⟩ }

val no_error : ∀a∈int, reduced_error⟨0,a,a,Zero,0⟩ = fun a {
  let g = 0; let b = abs a; let u = unit64 {}; let l = bits64 {} *ₙ u; sub_zero_right a; add_inv a; add_n_zero b; leq_refl b; mul_n_zero (bits64 {}); mul_n_zero S[largest64 {}];
  let state : sum_state64⟨0,a,a - Zero,0,b +ₙ 0⟩ = { error = {}, size = {}, bound = {} };
  let products : product_errors⟨0,Zero,0,Zero,0⟩ = { r = g, dist = {}, size = {}, bound = {} };
  { f = Zero, g = g, e = g, state = state, products = products } }

val move_sub : ∀a f w∈int, (a - f) + opp w ≡ a - (w + f) = fun a f w {
  add_associative a (opp f) (opp w); add_opp_opp f w; add_commutative f w; qed }

val one_step : ∀m q∈nat, ∀v x y∈float64, ∀a t∈int, f64_finite (v -ᶠ x *ᶠ y) ⇒
    reduced_error⟨m,f64_value v,a,t,q⟩ ⇒
    reduced_error⟨S[m],f64_value (v -ᶠ x *ᶠ y),a,f64_value x * f64_value y + t,
                  abs (f64_value x * f64_value y) +ₙ q⟩ = fun m q v x y a t h r {
  let p = x *ᶠ y; let z = f64_opp p; f64_sub_opp v p; f64_sub_right v p {}; f64_opp_finite p {}; f64_opp_value p {};
  let w = f64_value p; let f = r.f; let g = r.g; let e = r.e; let b = abs a; abs_opp w;
  let s = f64_sum_step m e (b +ₙ g) v z (a - f) {} r.state;
  let pr = one_product x y {}; let u = f64_value x * f64_value y;
  let prs = more_products m (abs w) (abs u) g q w u f t pr r.products;
  move_sub a f w; add_assoc2 b g (abs w); add_comm g (abs w);
  let f2 = w + f; let g2 = abs w +ₙ g;
  { f = f2, g = g2, e = s.e, state = s.state, products = prs }
}

val rec all_steps : ∀n∈uint64, ∀a c∈cells⟨n⟩, ∀i j∈upto⟨n⟩, ∀o, ∀p∈sized64⟨o⟩, ∀h∈u64_leq p.int n,
    f64_finite (reduced n a c i j p h) ⇒
    reduced_error⟨to_nat p.int,f64_value (reduced n a c i j p h),f64_value (a i j),
                  lu_products n c i j p h,lu_sizes n c i j p h⟩ = fun n a c i j p h hf {
  let m = p.int; to_nat_zero;
  case p {
    0u64     → eq_zero64 m {}; no_error (f64_value (a i j))
    q + 1u64 →
      use pred_leq m n {} {}; use dec64 m {}; let k = q.int; let x = c i k; let y = c k j;
      let v = reduced n a c i j q {}; let l = x *ᶠ y; f64_sub_left v l {};
      let t = lu_products n c i j q {}; let s = lu_sizes n c i j q {};
      one_step (to_nat k) s v x y (f64_value (a i j)) t {} (all_steps n a c i j q {} {})
  }
}

//// The two parts of the result /////////////////////////////////////////////

// The exact value of [a] is close to the exact sum [t] of the products and of the result [v]. With
// u = 2^-53 and w = |a| + q + r, where [q] is the sum of the absolute values of the products, the distance
// is at most m * u * w + u * q, and a term for the smallest numbers. The unit is the one of the products.
type upper_bound⟨m:τ,v:τ,a:τ,t:τ,q:τ,r:τ⟩ = { main : bits64 {} *ₙ abs ((a * unit64 {} - t) - v * unit64 {})
             ≤ₙ m *ₙ (abs a *ₙ unit64 {} +ₙ (q +ₙ r)) +ₙ (q +ₙ m *ₙ (bits64 {} *ₙ unit64 {}))
  ; second : bits64 {} *ₙ r ≤ₙ q +ₙ m *ₙ (bits64 {} *ₙ unit64 {}) }
type upper_error⟨m:τ,v:τ,a:τ,t:τ,q:τ⟩ = ∃r, { r : r∈nat ; bound : upper_bound⟨m,v,a,t,q,r⟩ }

val split_distance : ∀x y z t∈int, (x - t) - z ≡ ((x - y) - z) + (y - t) = fun x y z t {
  let z2 = opp z; let t2 = opp t; let y2 = opp y; let k = x + y2;
  add_associative k z2 (y + t2); add_commutative z2 (y + t2); add_associative k (y + t2) z2;
  add_associative x y2 (y + t2); add_associative y2 y t2; add_commutative y2 y; add_inv y; qed }

val reduced_upper : ∀m q∈nat, ∀v a t∈int, ∀h∈reduced_error⟨m,v,a,t,q⟩,
    upper_bound⟨m,v,a,t,q,h.products.r⟩ = fun m q v a t h {
  let b = bits64 {}; let u = unit64 {}; let st = h.state; let pr = h.products; let f = h.f; let g = h.g; let e = h.e;
  use st.error; use st.bound; let r = pr.r; use pr.dist; use pr.size; use pr.bound; abs_nat u; leq_refl u; leq_refl b;
  let k = a - f; let x = a * u; let y = f * u; let z = v * u; let aa = abs a;
  // (a * u - t) - v * u = ((a - f) - v) * u + (f * u - t)
  sub_mul a f u; sub_mul k v u; split_distance x y z t; abs_sub k v; abs_mul (k - v) u;
  let d = abs (v - k); leq_mul d u e u {} {}; let c = e *ₙ u;
  let s = abs ((x - t) - z); abs_add ((k - v) * u) (y - t); leq_add (d *ₙ u) (abs (y - t)) c r {} {};
  leq_trans s (d *ₙ u +ₙ abs (y - t)) (c +ₙ r) {} {};
  leq_mul b s b (c +ₙ r) {} {}; mul_dist_l b c r;
  mul_assoc b e u; let o = aa +ₙ g; leq_mul (b *ₙ e) u (m *ₙ o) u {} {}; mul_assoc m o u; mul_dist_r aa g u;
  let au = aa *ₙ u; leq_refl au; leq_add au (g *ₙ u) au (q +ₙ r) {} {}; leq_refl m;
  let w = au +ₙ (q +ₙ r); leq_mul m (o *ₙ u) m w {} {};
  leq_trans (b *ₙ c) (m *ₙ (o *ₙ u)) (m *ₙ w) {} {};
  let l = q +ₙ m *ₙ (b *ₙ u); leq_add (b *ₙ c) (b *ₙ r) (m *ₙ w) l {} {};
  leq_trans (b *ₙ s) (b *ₙ c +ₙ b *ₙ r) (m *ₙ w +ₙ l) {} {};
  { main = {}, second = {} }
}

val f64_div_rounding : ∀x y∈float64, f64_finite y ⇒ f64_finite (x /ᶠ y) ⇒
    fraction64⟨f64_value (x /ᶠ y),f64_value x * unit64 {},f64_value y⟩ = fun x y h1 h2 {
  f64_div_left x y {}; f64_div_overflow x y {} {}; let t = f64_value x * unit64 {}; let d = abs (f64_value y);
  { near = f64_div_nearest x y {} {}, bound = fits_bound t d {} } }
// Nothing is divided by 0 if the result is finite.
val f64_divisor : ∀x y∈float64, f64_finite y ⇒ f64_finite (x /ᶠ y) ⇒ 1 ≤ₙ abs (f64_value y) = fun x y h1 h2 {
  f64_div_left x y {}; f64_div_overflow x y {} {}; let t = f64_value x * unit64 {}; let d = abs (f64_value y);
  case d {
    Zero → let b = largest64 {}; let g = pow2 (last64 {}); mul_n_zero g; mul_n_zero (b +ₙ S[b]);
           let l = (b +ₙ S[b]) *ₙ (g *ₙ d); show l ≡ 0; let a = abs t; let e = a +ₙ a; zero_leq e;
           show f64_fits_over t d ≡ false; ✂
    S[p] → zero_leq p; qed
  }
}
val f64_div_error : ∀x y∈float64, f64_finite y ⇒ f64_finite (x /ᶠ y) ⇒
    bits64 {} *ₙ abs (f64_value (x /ᶠ y) * f64_value y - f64_value x * unit64 {})
      ≤ₙ abs (f64_value x) *ₙ unit64 {} +ₙ bits64 {} *ₙ abs (f64_value y) = fun x y h1 h2 {
  let u = unit64 {}; let w = f64_value y; let vx = f64_value x; let t = vx * u; let s = f64_value (x /ᶠ y);
  let n = bits64 {}; f64_divisor x y {} {}; abs_mul vx u; abs_nat u;
  let r = abs (s * w - t); let a = abs t; let d = abs w; let l = n *ₙ d;
  let e : small_error⟨largest64 {},t,d,r⟩ =
    rounding_error (format64 {}) (last64 {}) s t w {} (f64_div_rounding x y {} {});
  case e {
    Relative → leq_add_r l a; leq_trans (n *ₙ r) a (a +ₙ l) {} {}; qed
    Small    → leq_add_l r r; leq_trans r (r +ₙ r) d {} {}; leq_refl n; leq_mul n r n d {} {};
               leq_add_l a l; leq_trans (n *ₙ r) l (a +ₙ l) {} {}; qed
  }
}

// The same for a factor [c], which is multiplied by the diagonal element [d]. There is one more error
// for the division: u * (w + s), where s ≤ m * u * w, and a term for the smallest numbers.
type lower_error⟨m:τ,c:τ,d:τ,a:τ,t:τ,q:τ⟩ = ∃r s, { r : r∈nat ; s : s∈nat
  ; main : bits64 {} *ₙ abs ((a * unit64 {} - t) - c * d)
             ≤ₙ (m *ₙ (abs a *ₙ unit64 {} +ₙ (q +ₙ r)) +ₙ (q +ₙ m *ₙ (bits64 {} *ₙ unit64 {})))
                +ₙ (((abs a *ₙ unit64 {} +ₙ (q +ₙ r)) +ₙ s) +ₙ bits64 {} *ₙ abs d)
  ; second : bits64 {} *ₙ r ≤ₙ q +ₙ m *ₙ (bits64 {} *ₙ unit64 {})
  ; third : bits64 {} *ₙ s ≤ₙ m *ₙ (abs a *ₙ unit64 {} +ₙ (q +ₙ r)) }

// The size of the number which is divided.
val divided_size : ∀m q∈nat, ∀v a t∈int, ∀h∈reduced_error⟨m,v,a,t,q⟩,
    abs v *ₙ unit64 {} ≤ₙ (abs a *ₙ unit64 {} +ₙ (q +ₙ h.products.r)) +ₙ h.e *ₙ unit64 {} = fun m q v a t h {
  let u = unit64 {}; let st = h.state; let pr = h.products; let e = h.e; let g = h.g; let r = pr.r;
  use st.error; use st.size; use pr.size; let aa = abs a; let o = aa +ₙ g; let au = aa *ₙ u; leq_refl u;
  let k = a - h.f; let av = abs v; triangle v k Zero; sub_zero_right v; sub_zero_right k;
  leq_add (abs (v - k)) (abs k) e o {} {}; leq_trans av (abs (v - k) +ₙ abs k) (e +ₙ o) {} {};
  leq_mul av u (e +ₙ o) u {} {}; mul_dist_r e o u; mul_dist_r aa g u; leq_refl au;
  let s = e *ₙ u; leq_refl s; let w = au +ₙ (q +ₙ r);
  leq_add au (g *ₙ u) au (q +ₙ r) {} {}; leq_add s (o *ₙ u) s w {} {}; add_comm s w;
  leq_trans (av *ₙ u) (s +ₙ o *ₙ u) (w +ₙ s) {} {}
}
val subtraction_errors : ∀m q∈nat, ∀v a t∈int, ∀h∈reduced_error⟨m,v,a,t,q⟩,
    bits64 {} *ₙ (h.e *ₙ unit64 {}) ≤ₙ m *ₙ (abs a *ₙ unit64 {} +ₙ (q +ₙ h.products.r)) = fun m q v a t h {
  let b = bits64 {}; let u = unit64 {}; let st = h.state; let pr = h.products; let e = h.e; let g = h.g; let r = pr.r;
  use st.bound; use pr.size; let aa = abs a; let o = aa +ₙ g; let au = aa *ₙ u; leq_refl u; leq_refl au; leq_refl m;
  let w = au +ₙ (q +ₙ r); mul_dist_r aa g u; leq_add au (g *ₙ u) au (q +ₙ r) {} {};
  mul_assoc b e u; leq_mul (b *ₙ e) u (m *ₙ o) u {} {}; mul_assoc m o u; leq_mul m (o *ₙ u) m w {} {};
  leq_trans (b *ₙ (e *ₙ u)) (m *ₙ (o *ₙ u)) (m *ₙ w) {} {}
}
val two_errors : ∀b m1 m2∈nat, ∀x y z∈int, b *ₙ abs (x - y) ≤ₙ m1 ⇒ b *ₙ abs (z - y) ≤ₙ m2 ⇒
    b *ₙ abs (x - z) ≤ₙ m1 +ₙ m2 = fun b m1 m2 x y z h1 h2 {
  triangle x y z; abs_sub y z; let e1 = abs (x - y); let e2 = abs (z - y); let e3 = abs (x - z); leq_refl b;
  leq_mul b e3 b (e1 +ₙ e2) {} {}; mul_dist_l b e1 e2; leq_add (b *ₙ e1) (b *ₙ e2) m1 m2 {} {};
  leq_trans (b *ₙ e3) (b *ₙ e1 +ₙ b *ₙ e2) (m1 +ₙ m2) {} {} }

val reduced_lower : ∀m q∈nat, ∀x y∈float64, ∀a t∈int, f64_finite y ⇒ f64_finite (x /ᶠ y) ⇒
    reduced_error⟨m,f64_value x,a,t,q⟩ ⇒ lower_error⟨m,f64_value (x /ᶠ y),f64_value y,a,t,q⟩ =
  fun m q x y a t h1 h2 h {
    let v = f64_value x; let d = f64_value y; let c = f64_value (x /ᶠ y); let b = bits64 {}; let u = unit64 {};
    let r = h.products.r; let s = h.e *ₙ u; let w = abs a *ₙ u +ₙ (q +ₙ r); let l = b *ₙ abs d;
    let k1 = b *ₙ abs (c * d - v * u); let k2 = (w +ₙ s) +ₙ l;
    show k1 ≤ₙ k2 using {
      f64_div_error x y {} {}; divided_size m q v a t h; leq_refl l; let z = abs v *ₙ u;
      leq_add z l (w +ₙ s) l {} {}; leq_trans k1 (z +ₙ l) k2 {} {} };
    let m1 = m *ₙ w +ₙ (q +ₙ m *ₙ (b *ₙ u));
    let up = reduced_upper m q v a t h; use up.main; use up.second;
    two_errors b m1 k2 (a * u - t) (v * u) (c * d) {} {};
    subtraction_errors m q v a t h;
    { r = r, s = s, main = {}, second = {}, third = {} }
  }

//// The theorem //////////////////////////////////////////////////////////////

// The numbers [c] computed by the program from [a], for the row [i] and the column [j].
val lu_upper_error : ∀d n∈uint64, ∀t∈square⟨float64,n⟩, ∀i j∈upto⟨n⟩, u64_lt j i ≡ false ⇒
    f64_finite (get_cell n (lu d n t) i j) ⇒
    upper_error⟨to_nat i,f64_value (get_cell n (lu d n t) i j),f64_value (get_cell n t i j),
                lu_products n (get_cell n (lu d n t)) i j (sized i) {},
                lu_sizes n (get_cell n (lu d n t)) i j (sized i) {}⟩ = fun d n t i j h hf {
  let r = lu d n t; let a = get_cell n t; let c = get_cell n r; lu_cells d n t i j; let k = sized i;
  let x = reduced n a c i j k {}; let p = lu_products n c i j k {}; let q = lu_sizes n c i j k {};
  let e = all_steps n a c i j k {} {};
  { r = e.products.r, bound = reduced_upper (to_nat i) q (f64_value x) (f64_value (a i j)) p e }
}
val lu_lower_error : ∀d n∈uint64, ∀t∈square⟨float64,n⟩, ∀i j∈upto⟨n⟩, u64_lt j i ⇒
    f64_finite (get_cell n (lu d n t) j j) ⇒ f64_finite (get_cell n (lu d n t) i j) ⇒
    lower_error⟨to_nat j,f64_value (get_cell n (lu d n t) i j),f64_value (get_cell n (lu d n t) j j),
                f64_value (get_cell n t i j),lu_products n (get_cell n (lu d n t)) i j (sized j) {},
                lu_sizes n (get_cell n (lu d n t)) i j (sized j) {}⟩ = fun d n t i j h hd hf {
  let r = lu d n t; let a = get_cell n t; let c = get_cell n r; lu_cells d n t i j; let k = sized j;
  let x = reduced n a c i j k {}; let y = c j j; let p = lu_products n c i j k {}; let q = lu_sizes n c i j k {};
  f64_div_left x y {}; let e = all_steps n a c i j k {} {};
  reduced_lower (to_nat j) q x y (f64_value (a i j)) p {} {} e
}

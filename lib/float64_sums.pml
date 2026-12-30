// Sums of numbers of [float64], with a proved bound of their error.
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

type family64⟨n⟩ = upto⟨n⟩ ⇒ float64

// acc + x k + ... + x 1 + x 0, in this order.
val rec #loop f64_sum_from : ∀n∈uint64, family64⟨n⟩ ⇒ ∀o, ∀k∈sized64⟨o⟩, u64_leq k.int n ⇒ float64 ⇒ float64 =
  fun n x k h acc {
    let i = k.int; let acc = acc +ᶠ x i;
    case k { 0u64 → acc | p + 1u64 → use pred_leq i n {} {}; f64_sum_from n x p {} acc }
  }
val f64_sum : ∀n∈uint64, family64⟨n⟩ ⇒ float64 = fun n x {
  use leq_refl64 n; f64_sum_from n x (sized n) {} 0f64 }

//// The exact sums ///////////////////////////////////////////////////////////

val rec values : ∀n∈uint64, family64⟨n⟩ ⇒ ∀o, ∀k∈sized64⟨o⟩, u64_leq k.int n ⇒ int = fun n x k h {
  let v = f64_value (x k.int);
  case k { 0u64 → v | p + 1u64 → use pred_leq k.int n {} {}; v + values n x p {} } }
val rec sizes : ∀n∈uint64, family64⟨n⟩ ⇒ ∀o, ∀k∈sized64⟨o⟩, u64_leq k.int n ⇒ nat = fun n x k h {
  let v = abs (f64_value (x k.int));
  case k { 0u64 → v | p + 1u64 → use pred_leq k.int n {} {}; v +ₙ sizes n x p {} } }

// The exact sum [l], with the terms from [k] to 0.
val add_values : ∀n∈uint64, family64⟨n⟩ ⇒ ∀o, ∀k∈sized64⟨o⟩, u64_leq k.int n ⇒ sums ⇒ sums = fun n x k h l {
  { count = S[l.count +ₙ to_nat k.int], total = l.total + values n x k {}, size = l.size +ₙ sizes n x k {} } }

// If the result is finite, all the numbers are finite.
val rec sum_finite : ∀n∈uint64, ∀x∈family64⟨n⟩, ∀o, ∀k∈sized64⟨o⟩, ∀h∈u64_leq k.int n, ∀acc∈float64,
    f64_finite (f64_sum_from n x k h acc) ⇒ f64_finite (acc +ᶠ x k.int) = fun n x k h acc hf {
  let i = k.int; let v = x i; let s = acc +ᶠ v;
  case k {
    0u64     → qed
    p + 1u64 → use pred_leq i n {} {}; sum_finite n x p {} s {}; let w = x p.int; f64_add_left s w {}
  }
}

type sum_state64⟨l:τ,s:τ,e:τ⟩ = sum_state⟨format64 {},l,s,e⟩
type sum_error64⟨l:τ,s:τ⟩ = ∃e, { e : e∈nat ; state : sum_state64⟨l,s,e⟩ }

val f64_sum_step : ∀l∈sums, ∀s x∈float64, f64_finite (s +ᶠ x) ⇒ sum_error64⟨l,f64_value s⟩ ⇒
    sum_error64⟨add_term l (f64_value x),f64_value (s +ᶠ x)⟩ = fun l s x h state {
  f64_add_left s x {}; f64_add_right s x {}; let r = s +ᶠ x;
  let vs = f64_value s; let vx = f64_value x; let vr = f64_value r;
  let e = state.e +ₙ abs (vr - (vs + vx)); let k = add_term l vx;
  let state : sum_state64⟨k,vr,e⟩ =
    sum_step (format64 {}) l state.e (f64_number s) (f64_number r) vx state.state (f64_add_rounding s x {});
  { e = e, state = state }
}

val rec sum_from_error : ∀n∈uint64, ∀x∈family64⟨n⟩, ∀o, ∀k∈sized64⟨o⟩, u64_leq k.int n ⇒ ∀acc∈float64, ∀l∈sums,
    f64_finite (f64_sum_from n x k {} acc) ⇒ sum_error64⟨l,f64_value acc⟩ ⇒
    sum_error64⟨add_values n x k {} l,f64_value (f64_sum_from n x k {} acc)⟩ = fun n x k h acc l hf state {
  let i = k.int; let v = x i; let s = acc +ᶠ v; sum_finite n x k {} acc {}; let w = f64_value v; let aw = abs w;
  let r = f64_sum_step l acc v {} state; let m = l.count; add_n_zero m; to_nat_zero;
  case k {
    0u64     → eq_zero64 i {}; r
    p + 1u64 →
      use pred_leq i n {} {}; use dec64 i {}; let j = to_nat p.int; add_n_succ m j;
      let ts = values n x p {}; let as = sizes n x p {};
      add_associative l.total w ts; add_assoc2 l.size aw as; let l2 = add_term l w;
      let count = S[l2.count +ₙ j]; let total = l2.total + ts; let size = l2.size +ₙ as;
      show add_values n x k {} l ≡ { count = count, total = total, size = size };
      sum_from_error n x p {} s l2 {} r
  }
}

// The value of the sum, and the sum of the absolute values.
val exact_sum : ∀n∈uint64, family64⟨n⟩ ⇒ int = fun n x { use leq_refl64 n; values n x (sized n) {} }
val absolute_sum : ∀n∈uint64, family64⟨n⟩ ⇒ nat = fun n x { use leq_refl64 n; sizes n x (sized n) {} }

val pow2_zero_mul : ∀e∈nat, 0 *ₙ pow2 e ≡ 0 = fun e { let g = pow2 e; qed }
val zero_value64 : {} ⇒ f64_value 0f64 ≡ Zero = fun _ { to_nat_zero; pow2_zero_mul (to_nat (f64_parts 0f64).exponent) }

val no_term : sums = { count = 0, total = Zero, size = 0 }
// Without any addition, there is no error.
val exact_state : ∀t∈int, ∀a∈nat, abs t ≤ₙ a ⇒ sum_state64⟨{ count = 0, total = t, size = a },t,0⟩ = fun t a h {
  let f = format64 {}; let b = f.b; mul_n_zero S[b]; add_inv t; { error = {}, size = {}, bound = {} } }
val exact_sums : ∀n∈uint64, family64⟨n⟩ ⇒ sums = fun n x {
  { count = S[to_nat n], total = exact_sum n x, size = absolute_sum n x } }
val all_values : ∀n∈uint64, ∀x∈family64⟨n⟩, exact_sums n x ≡ add_values n x (sized n) {} no_term =
  fun n x { use leq_refl64 n; let t = values n x (sized n) {}; let a = sizes n x (sized n) {};
    show exact_sum n x ≡ t; show absolute_sum n x ≡ a; qed }
val bits64 : {} ⇒ nat = fun _ { S[largest64 {}] }

// The error is at most 2^-53 * (n + 1) * (|x 0| + ... + |x n|), for the n + 1 additions.
val f64_sum_error : ∀n∈uint64, ∀x∈family64⟨n⟩, f64_finite (f64_sum n x) ⇒
    bits64 {} *ₙ abs (f64_value (f64_sum n x) - exact_sum n x) ≤ₙ S[to_nat n] *ₙ absolute_sum n x =
  fun n x h {
    use leq_refl64 n; zero_value64 {}; use bounds64 {}; let b = bits64 {}; mul_n_zero b;
    let r = sum_from_error n x (sized n) {} 0f64 no_term {} { e = 0, state = exact_state Zero 0 {} };
    let st = r.state; use st.error; use st.bound; all_values n x;
    let v = exact_sum n x; let a = absolute_sum n x; let d = abs (f64_value (f64_sum n x) - v);
    leq_refl b; leq_mul b d b r.e {} {};
    leq_trans (b *ₙ d) (b *ₙ r.e) (S[to_nat n] *ₙ a) {} {}
  }

//// Compensated sum //////////////////////////////////////////////////////////

// The errors of the additions are computed exactly by 2Sum, and their sum is added at the end: the
// result is almost as precise as with twice more bits (T. Ogita, S. M. Rump and S. Oishi, Accurate
// sum and dot product, SIAM J. Sci. Comput., 2005).
val rec #loop f64_sum2_from : ∀n∈uint64, family64⟨n⟩ ⇒ ∀o, ∀k∈sized64⟨o⟩, u64_leq k.int n ⇒
    float64 ⇒ float64 ⇒ float64 = fun n x k h acc err {
  let i = k.int; let r = f64_two_sum acc (x i); let acc = r.sum; let err = err +ᶠ r.error;
  case k { 0u64 → acc +ᶠ err | p + 1u64 → use pred_leq i n {} {}; f64_sum2_from n x p {} acc err }
}
val f64_sum2 : ∀n∈uint64, family64⟨n⟩ ⇒ float64 = fun n x {
  use leq_refl64 n; f64_sum2_from n x (sized n) {} 0f64 0f64 }

val two_sum_result : ∀x y∈float64, (f64_two_sum x y).sum ≡ x +ᶠ y = fun x y {
  let s = x +ᶠ y; let v = s -ᶠ x; let back = s -ᶠ v; let l = x -ᶠ back; let r = y -ᶠ v; let e = l +ᶠ r; qed }

// All the operations are finite if the result is.
type finite_step⟨s,x,c⟩ = { sum : f64_finite (s +ᶠ x) ; error : f64_finite (f64_two_sum s x).error
                          ; next : f64_finite (c +ᶠ (f64_two_sum s x).error) }
val finite_error : ∀s x c∈float64, f64_finite (s +ᶠ x) ⇒ f64_finite (c +ᶠ (f64_two_sum s x).error) ⇒
    finite_step⟨s,x,c⟩ = fun s x c h1 h2 {
  let r = f64_two_sum s x; f64_add_right c r.error {}; { sum = {}, error = {}, next = {} } }
val rec sum2_finite : ∀n∈uint64, ∀x∈family64⟨n⟩, ∀o, ∀k∈sized64⟨o⟩, ∀h∈u64_leq k.int n, ∀s c∈float64,
    f64_finite (f64_sum2_from n x k h s c) ⇒ finite_step⟨s,x k.int,c⟩ = fun n x k h s c hf {
  let i = k.int; let v = x i; let r = f64_two_sum s v; let s1 = r.sum; let c1 = c +ᶠ r.error;
  two_sum_result s v; let s2 = s +ᶠ v;
  case k {
    0u64     → f64_add_left s1 c1 {}; f64_add_right s1 c1 {}; finite_error s v c {} {}
    p + 1u64 → use pred_leq i n {} {}; let f = sum2_finite n x p {} s1 c1 {}; let w = x p.int; use f.sum; use f.next;
               f64_add_left s1 w {}; f64_add_left c1 (f64_two_sum s1 w).error {}; finite_error s v c {} {}
  }
}

val f64_sub_left : ∀x y∈float64, f64_finite (x -ᶠ y) ⇒ f64_finite x = fun x y h {
  let z = f64_opp y; f64_sub_opp x y; f64_add_left x z {} }
val f64_sub_right : ∀x y∈float64, f64_finite (x -ᶠ y) ⇒ f64_finite y = fun x y h {
  let z = f64_opp y; f64_sub_opp x y; f64_add_right x z {}; f64_opp_operand y {} }
val move_error : ∀r q s x∈int, r + (q + ((s + x) - r)) ≡ (s + q) + x = fun r q s x {
  let y = s + x; add_commutative q (y - r); add_associative r (y - r) q; add_commutative y (opp r);
  add_associative r (opp r) y; add_inv r; add_associative s x q; add_commutative x q; add_associative s q x; qed }

// The state of the loop: [s] and the exact sum of the errors [q] give the exact sum, and [c] is the
// computed sum of the errors.
type sum2_state⟨l:τ,s:τ,c:τ⟩ = ∃q, { q : q∈(sums | q.count ≡ l.count) ; exact : s + q.total ≡ l.total
  ; main : sum_state64⟨l,s,q.size⟩ ; errors : sum_error64⟨q,c⟩ }

val f64_sum2_step : ∀l∈sums, ∀s x c∈float64, finite_step⟨s,x,c⟩ ⇒ sum2_state⟨l,f64_value s,f64_value c⟩ ⇒
    sum2_state⟨add_term l (f64_value x),f64_value (s +ᶠ x),f64_value (c +ᶠ (f64_two_sum s x).error)⟩ =
  fun l s x c f state {
    use f.sum; use f.error; use f.next; use state.exact; let r = s +ᶠ x; let v = r -ᶠ s;
    let d = (f64_two_sum s x).error; let left = s -ᶠ (r -ᶠ v); let right = x -ᶠ v;
    f64_add_right left right {}; f64_sub_left x v {}; f64_sub_right x v {}; f64_add_left s x {}; f64_add_right s x {};
    let ex = f64_two_sum_exact s x {} {}; use ex.value;
    let vs = f64_value s; let vx = f64_value x; let vr = f64_value r; let vd = f64_value d;
    let q = state.q; let e = q.total; let t = l.total;
    let e2 = e + vd; let t2 = t + vx; let ed = q.size +ₙ abs vd; let ad = l.size +ₙ abs vx;
    let q2 = add_term q vd; let l2 = add_term l vx; abs_sub vr (vs + vx);
    // the exact sum: r + (q + ((s + x) - r)) = (s + q) + x
    show vr + e2 ≡ t2 using move_error vr e vs vx;
    let er = abs (vr - (vs + vx)); show q2.size ≡ q.size +ₙ er;
    let main : sum_state64⟨l2,vr,q2.size⟩ =
      sum_step (format64 {}) l q.size (f64_number s) (f64_number r) vx state.main (f64_add_rounding s x {});
    { q = q2, exact = {}, main = main, errors = f64_sum_step q c d {} state.errors }
  }

// The error of the result [r] for m terms: |r - t| ≤ u * |t| + (1 + u) * e and e ≤ m^2 * u^2 * a, where
// t is the exact sum, a the sum of the absolute values, and u = 2^-53.
type compensated⟨l:τ,r:τ⟩ = ∃e, { e : e∈nat
  ; main : bits64 {} *ₙ abs (r - l.total) ≤ₙ abs l.total +ₙ S[bits64 {}] *ₙ e
  ; second : bits64 {} *ₙ (bits64 {} *ₙ e) ≤ₙ l.count *ₙ (l.count *ₙ l.size) }

val f64_add_bound : ∀x y∈finite64, f64_finite (x +ᶠ y) ⇒
    bits64 {} *ₙ abs (f64_value (x +ᶠ y) - (f64_value x + f64_value y)) ≤ₙ abs (f64_value x + f64_value y) =
  fun x y h {
    use bounds64 {}; let f = format64 {}; let b = f.b; let r = f64_value (x +ᶠ y); let t = f64_value x + f64_value y;
    addition_error f r t (f64_add_rounding x y {}) }

val sum2_end : ∀l∈sums, ∀s c∈float64, f64_finite (s +ᶠ c) ⇒ sum2_state⟨l,f64_value s,f64_value c⟩ ⇒
    compensated⟨l,f64_value (s +ᶠ c)⟩ = fun l s c h state {
  f64_add_left s c {}; f64_add_right s c {}; use bounds64 {}; let n = bits64 {}; let r = f64_value (s +ᶠ c);
  let m = l.count; let a = l.size; let t = l.total; let vs = f64_value s; let vc = f64_value c; let y = vs + vc;
  let k = state.q; let q = k.total; let er = state.errors; let e = er.e; let es = er.state; let mn = state.main;
  use state.exact; use es.error; use es.bound; use mn.bound;
  // the distance of s + c to t is the one of c to q
  add_commutative vs vc; add_commutative vs q; sub_common vc q vs; let d = abs (y - t); show d ≤ₙ e;
  f64_add_bound s c {};
  triangle r y t; leq_refl n; let p = abs (r - y); let g = abs (r - t);
  leq_refl p; leq_add p d p e {} {}; leq_trans g (p +ₙ d) (p +ₙ e) {} {}; leq_mul n g n (p +ₙ e) {} {};
  mul_dist_l n p e;
  triangle y t Zero; sub_zero_right y; sub_zero_right t; let at = abs t; leq_refl at;
  leq_add d at e at {} {}; leq_trans (abs y) (d +ₙ at) (e +ₙ at) {} {};
  leq_trans (n *ₙ p) (abs y) (e +ₙ at) {} {}; let ne = n *ₙ e; leq_refl ne;
  leq_add (n *ₙ p) ne (e +ₙ at) ne {} {}; leq_trans (n *ₙ g) (n *ₙ p +ₙ ne) ((e +ₙ at) +ₙ ne) {} {};
  add_comm e at; add_assoc2 at e ne;
  // n * (n * e) ≤ n * (m * e1) = m * (n * e1) ≤ m * (m * a)
  let e1 = k.size; leq_mul n ne n (m *ₙ e1) {} {}; exchange n m e1; leq_refl m;
  leq_mul m (n *ₙ e1) m (m *ₙ a) {} {}; leq_trans (n *ₙ ne) (n *ₙ (m *ₙ e1)) (m *ₙ (m *ₙ a)) {} {};
  { e = e, main = {}, second = {} }
}

val rec sum2_from_error : ∀n∈uint64, ∀x∈family64⟨n⟩, ∀o, ∀k∈sized64⟨o⟩, u64_leq k.int n ⇒ ∀s c∈float64, ∀l∈sums,
    f64_finite (f64_sum2_from n x k {} s c) ⇒ sum2_state⟨l,f64_value s,f64_value c⟩ ⇒
    compensated⟨add_values n x k {} l,f64_value (f64_sum2_from n x k {} s c)⟩ = fun n x k h s c l hf state {
  let i = k.int; let v = x i; let f = sum2_finite n x k {} s c {}; use f.sum; use f.next;
  let w = f64_value v; let aw = abs w; let st = f64_sum2_step l s v c f state; two_sum_result s v;
  let r = f64_two_sum s v; let s1 = r.sum; let c1 = c +ᶠ r.error; let m = l.count; add_n_zero m; to_nat_zero;
  let l2 = add_term l w;
  case k {
    0u64     → eq_zero64 i {}; sum2_end l2 s1 c1 {} st
    p + 1u64 →
      use pred_leq i n {} {}; use dec64 i {}; let j = to_nat p.int; add_n_succ m j;
      let ts = values n x p {}; let as = sizes n x p {}; add_associative l.total w ts; add_assoc2 l.size aw as;
      let count = S[l2.count +ₙ j]; let total = l2.total + ts; let size = l2.size +ₙ as;
      show add_values n x k {} l ≡ { count = count, total = total, size = size };
      sum2_from_error n x p {} s1 c1 l2 {} st
  }
}

val f64_sum2_error : ∀n∈uint64, ∀x∈family64⟨n⟩, f64_finite (f64_sum2 n x) ⇒
    compensated⟨exact_sums n x,f64_value (f64_sum2 n x)⟩ = fun n x h {
  use leq_refl64 n; zero_value64 {}; mul_n_zero (bits64 {}); use bounds64 {};
  let empty : sum_state64⟨no_term,Zero,0⟩ = exact_state Zero 0 {};
  let state : sum2_state⟨no_term,f64_value 0f64,f64_value 0f64⟩ =
    { q = no_term, exact = {}, main = empty, errors = { e = 0, state = empty } };
  let k = sized n; show u64_leq k.int n;
  let r = sum2_from_error n x k {} 0f64 0f64 no_term {} state; use r.main; use r.second;
  all_values n x;
  { e = r.e, main = {}, second = {} }
}

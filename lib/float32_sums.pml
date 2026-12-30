// Sums of numbers of [float32], with a proved bound of their error.
include lib.bool
include lib.nat
include lib.uint32
include lib.float32
include lib.float32_parts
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
include lib.float32_exact
include lib.float32_sum

type family32⟨n⟩ = upto⟨n⟩ ⇒ float32

// acc + x k + ... + x 1 + x 0, in this order.
val rec #loop f32_sum_from : ∀n∈uint64, family32⟨n⟩ ⇒ ∀o, ∀k∈sized64⟨o⟩, u64_leq k.int n ⇒ float32 ⇒ float32 =
  fun n x k h acc {
    let i = k.int; let acc = acc +ᶠ₃₂ x i;
    case k { 0u64 → acc | p + 1u64 → use pred_leq i n {} {}; f32_sum_from n x p {} acc }
  }
val f32_sum : ∀n∈uint64, family32⟨n⟩ ⇒ float32 = fun n x {
  use leq_refl64 n; f32_sum_from n x (sized n) {} 0f32 }

//// The exact sums ///////////////////////////////////////////////////////////

val rec values : ∀n∈uint64, family32⟨n⟩ ⇒ ∀o, ∀k∈sized64⟨o⟩, u64_leq k.int n ⇒ int = fun n x k h {
  let v = f32_value (x k.int);
  case k { 0u64 → v | p + 1u64 → use pred_leq k.int n {} {}; v + values n x p {} } }
val rec sizes : ∀n∈uint64, family32⟨n⟩ ⇒ ∀o, ∀k∈sized64⟨o⟩, u64_leq k.int n ⇒ nat = fun n x k h {
  let v = abs (f32_value (x k.int));
  case k { 0u64 → v | p + 1u64 → use pred_leq k.int n {} {}; v +ₙ sizes n x p {} } }

// The exact sum [l], with the terms from [k] to 0.
val add_values : ∀n∈uint64, family32⟨n⟩ ⇒ ∀o, ∀k∈sized64⟨o⟩, u64_leq k.int n ⇒ sums ⇒ sums = fun n x k h l {
  { count = S[l.count +ₙ to_nat k.int], total = l.total + values n x k {}, size = l.size +ₙ sizes n x k {} } }

// If the result is finite, all the numbers are finite.
val rec sum_finite : ∀n∈uint64, ∀x∈family32⟨n⟩, ∀o, ∀k∈sized64⟨o⟩, ∀h∈u64_leq k.int n, ∀acc∈float32,
    f32_finite (f32_sum_from n x k h acc) ⇒ f32_finite (acc +ᶠ₃₂ x k.int) = fun n x k h acc hf {
  let i = k.int; let v = x i; let s = acc +ᶠ₃₂ v;
  case k {
    0u64     → qed
    p + 1u64 → use pred_leq i n {} {}; sum_finite n x p {} s {}; let w = x p.int; f32_add_left s w {}
  }
}

type sum_state32⟨l:τ,s:τ,e:τ⟩ = sum_state⟨format32 {},l,s,e⟩
type sum_error32⟨l:τ,s:τ⟩ = ∃e, { e : e∈nat ; state : sum_state32⟨l,s,e⟩ }

val f32_sum_step : ∀l∈sums, ∀s x∈float32, f32_finite (s +ᶠ₃₂ x) ⇒ sum_error32⟨l,f32_value s⟩ ⇒
    sum_error32⟨add_term l (f32_value x),f32_value (s +ᶠ₃₂ x)⟩ = fun l s x h state {
  f32_add_left s x {}; f32_add_right s x {}; let r = s +ᶠ₃₂ x;
  let vs = f32_value s; let vx = f32_value x; let vr = f32_value r;
  let e = state.e +ₙ abs (vr - (vs + vx)); let k = add_term l vx;
  let state : sum_state32⟨k,vr,e⟩ =
    sum_step (format32 {}) l state.e (f32_number s) (f32_number r) vx state.state (f32_add_rounding s x {});
  { e = e, state = state }
}

val rec sum_from_error : ∀n∈uint64, ∀x∈family32⟨n⟩, ∀o, ∀k∈sized64⟨o⟩, u64_leq k.int n ⇒ ∀acc∈float32, ∀l∈sums,
    f32_finite (f32_sum_from n x k {} acc) ⇒ sum_error32⟨l,f32_value acc⟩ ⇒
    sum_error32⟨add_values n x k {} l,f32_value (f32_sum_from n x k {} acc)⟩ = fun n x k h acc l hf state {
  let i = k.int; let v = x i; let s = acc +ᶠ₃₂ v; sum_finite n x k {} acc {}; let w = f32_value v; let aw = abs w;
  let r = f32_sum_step l acc v {} state; let m = l.count; add_n_zero m; to_nat_zero;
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
val exact_sum : ∀n∈uint64, family32⟨n⟩ ⇒ int = fun n x { use leq_refl64 n; values n x (sized n) {} }
val absolute_sum : ∀n∈uint64, family32⟨n⟩ ⇒ nat = fun n x { use leq_refl64 n; sizes n x (sized n) {} }

val pow2_zero_mul : ∀e∈nat, 0 *ₙ pow2 e ≡ 0 = fun e { let g = pow2 e; qed }
val zero_value32 : {} ⇒ f32_value 0f32 ≡ Zero = fun _ { to_nat_zero; pow2_zero_mul (to_nat (f32_parts 0f32).exponent) }

val no_term : sums = { count = 0, total = Zero, size = 0 }
// Without any addition, there is no error.
val exact_state : ∀t∈int, ∀a∈nat, abs t ≤ₙ a ⇒ sum_state32⟨{ count = 0, total = t, size = a },t,0⟩ = fun t a h {
  let f = format32 {}; let b = f.b; mul_n_zero S[b]; add_inv t; { error = {}, size = {}, bound = {} } }
val exact_sums : ∀n∈uint64, family32⟨n⟩ ⇒ sums = fun n x {
  { count = S[to_nat n], total = exact_sum n x, size = absolute_sum n x } }
val all_values : ∀n∈uint64, ∀x∈family32⟨n⟩, exact_sums n x ≡ add_values n x (sized n) {} no_term =
  fun n x { use leq_refl64 n; let t = values n x (sized n) {}; let a = sizes n x (sized n) {};
    show exact_sum n x ≡ t; show absolute_sum n x ≡ a; qed }
val bits32 : {} ⇒ nat = fun _ { S[largest32 {}] }

// The error is at most 2^-24 * (n + 1) * (|x 0| + ... + |x n|), for the n + 1 additions.
val f32_sum_error : ∀n∈uint64, ∀x∈family32⟨n⟩, f32_finite (f32_sum n x) ⇒
    bits32 {} *ₙ abs (f32_value (f32_sum n x) - exact_sum n x) ≤ₙ S[to_nat n] *ₙ absolute_sum n x =
  fun n x h {
    use leq_refl64 n; zero_value32 {}; use bounds32 {}; let b = bits32 {}; mul_n_zero b;
    let r = sum_from_error n x (sized n) {} 0f32 no_term {} { e = 0, state = exact_state Zero 0 {} };
    let st = r.state; use st.error; use st.bound; all_values n x;
    let v = exact_sum n x; let a = absolute_sum n x; let d = abs (f32_value (f32_sum n x) - v);
    leq_refl b; leq_mul b d b r.e {} {};
    leq_trans (b *ₙ d) (b *ₙ r.e) (S[to_nat n] *ₙ a) {} {}
  }

//// Compensated sum //////////////////////////////////////////////////////////

// The errors of the additions are computed exactly by 2Sum, and their sum is added at the end: the
// result is almost as precise as with twice more bits (T. Ogita, S. M. Rump and S. Oishi, Accurate
// sum and dot product, SIAM J. Sci. Comput., 2005).
val rec #loop f32_sum2_from : ∀n∈uint64, family32⟨n⟩ ⇒ ∀o, ∀k∈sized64⟨o⟩, u64_leq k.int n ⇒
    float32 ⇒ float32 ⇒ float32 = fun n x k h acc err {
  let i = k.int; let r = f32_two_sum acc (x i); let acc = r.sum; let err = err +ᶠ₃₂ r.error;
  case k { 0u64 → acc +ᶠ₃₂ err | p + 1u64 → use pred_leq i n {} {}; f32_sum2_from n x p {} acc err }
}
val f32_sum2 : ∀n∈uint64, family32⟨n⟩ ⇒ float32 = fun n x {
  use leq_refl64 n; f32_sum2_from n x (sized n) {} 0f32 0f32 }

val two_sum_result : ∀x y∈float32, (f32_two_sum x y).sum ≡ x +ᶠ₃₂ y = fun x y {
  let s = x +ᶠ₃₂ y; let v = s -ᶠ₃₂ x; let back = s -ᶠ₃₂ v; let l = x -ᶠ₃₂ back; let r = y -ᶠ₃₂ v; let e = l +ᶠ₃₂ r; qed }

// All the operations are finite if the result is.
type finite_step⟨s,x,c⟩ = { sum : f32_finite (s +ᶠ₃₂ x) ; error : f32_finite (f32_two_sum s x).error
                          ; next : f32_finite (c +ᶠ₃₂ (f32_two_sum s x).error) }
val finite_error : ∀s x c∈float32, f32_finite (s +ᶠ₃₂ x) ⇒ f32_finite (c +ᶠ₃₂ (f32_two_sum s x).error) ⇒
    finite_step⟨s,x,c⟩ = fun s x c h1 h2 {
  let r = f32_two_sum s x; f32_add_right c r.error {}; { sum = {}, error = {}, next = {} } }
val rec sum2_finite : ∀n∈uint64, ∀x∈family32⟨n⟩, ∀o, ∀k∈sized64⟨o⟩, ∀h∈u64_leq k.int n, ∀s c∈float32,
    f32_finite (f32_sum2_from n x k h s c) ⇒ finite_step⟨s,x k.int,c⟩ = fun n x k h s c hf {
  let i = k.int; let v = x i; let r = f32_two_sum s v; let s1 = r.sum; let c1 = c +ᶠ₃₂ r.error;
  two_sum_result s v; let s2 = s +ᶠ₃₂ v;
  case k {
    0u64     → f32_add_left s1 c1 {}; f32_add_right s1 c1 {}; finite_error s v c {} {}
    p + 1u64 → use pred_leq i n {} {}; let f = sum2_finite n x p {} s1 c1 {}; let w = x p.int; use f.sum; use f.next;
               f32_add_left s1 w {}; f32_add_left c1 (f32_two_sum s1 w).error {}; finite_error s v c {} {}
  }
}

val f32_sub_left : ∀x y∈float32, f32_finite (x -ᶠ₃₂ y) ⇒ f32_finite x = fun x y h {
  let z = f32_opp y; f32_sub_opp x y; f32_add_left x z {} }
val f32_sub_right : ∀x y∈float32, f32_finite (x -ᶠ₃₂ y) ⇒ f32_finite y = fun x y h {
  let z = f32_opp y; f32_sub_opp x y; f32_add_right x z {}; f32_opp_operand y {} }
val move_error : ∀r q s x∈int, r + (q + ((s + x) - r)) ≡ (s + q) + x = fun r q s x {
  let y = s + x; add_commutative q (y - r); add_associative r (y - r) q; add_commutative y (opp r);
  add_associative r (opp r) y; add_inv r; add_associative s x q; add_commutative x q; add_associative s q x; qed }

// The state of the loop: [s] and the exact sum of the errors [q] give the exact sum, and [c] is the
// computed sum of the errors.
type sum2_state⟨l:τ,s:τ,c:τ⟩ = ∃q, { q : q∈(sums | q.count ≡ l.count) ; exact : s + q.total ≡ l.total
  ; main : sum_state32⟨l,s,q.size⟩ ; errors : sum_error32⟨q,c⟩ }

val f32_sum2_step : ∀l∈sums, ∀s x c∈float32, finite_step⟨s,x,c⟩ ⇒ sum2_state⟨l,f32_value s,f32_value c⟩ ⇒
    sum2_state⟨add_term l (f32_value x),f32_value (s +ᶠ₃₂ x),f32_value (c +ᶠ₃₂ (f32_two_sum s x).error)⟩ =
  fun l s x c f state {
    use f.sum; use f.error; use f.next; use state.exact; let r = s +ᶠ₃₂ x; let v = r -ᶠ₃₂ s;
    let d = (f32_two_sum s x).error; let left = s -ᶠ₃₂ (r -ᶠ₃₂ v); let right = x -ᶠ₃₂ v;
    f32_add_right left right {}; f32_sub_left x v {}; f32_sub_right x v {}; f32_add_left s x {}; f32_add_right s x {};
    let ex = f32_two_sum_exact s x {} {}; use ex.value;
    let vs = f32_value s; let vx = f32_value x; let vr = f32_value r; let vd = f32_value d;
    let q = state.q; let e = q.total; let t = l.total;
    let e2 = e + vd; let t2 = t + vx; let ed = q.size +ₙ abs vd; let ad = l.size +ₙ abs vx;
    let q2 = add_term q vd; let l2 = add_term l vx; abs_sub vr (vs + vx);
    // the exact sum: r + (q + ((s + x) - r)) = (s + q) + x
    show vr + e2 ≡ t2 using move_error vr e vs vx;
    let er = abs (vr - (vs + vx)); show q2.size ≡ q.size +ₙ er;
    let main : sum_state32⟨l2,vr,q2.size⟩ =
      sum_step (format32 {}) l q.size (f32_number s) (f32_number r) vx state.main (f32_add_rounding s x {});
    { q = q2, exact = {}, main = main, errors = f32_sum_step q c d {} state.errors }
  }

// The error of the result [r] for m terms: |r - t| ≤ u * |t| + (1 + u) * e and e ≤ m^2 * u^2 * a, where
// t is the exact sum, a the sum of the absolute values, and u = 2^-24.
type compensated⟨l:τ,r:τ⟩ = ∃e, { e : e∈nat
  ; main : bits32 {} *ₙ abs (r - l.total) ≤ₙ abs l.total +ₙ S[bits32 {}] *ₙ e
  ; second : bits32 {} *ₙ (bits32 {} *ₙ e) ≤ₙ l.count *ₙ (l.count *ₙ l.size) }

val f32_add_bound : ∀x y∈finite32, f32_finite (x +ᶠ₃₂ y) ⇒
    bits32 {} *ₙ abs (f32_value (x +ᶠ₃₂ y) - (f32_value x + f32_value y)) ≤ₙ abs (f32_value x + f32_value y) =
  fun x y h {
    use bounds32 {}; let f = format32 {}; let b = f.b; let r = f32_value (x +ᶠ₃₂ y); let t = f32_value x + f32_value y;
    addition_error f r t (f32_add_rounding x y {}) }

val sum2_end : ∀l∈sums, ∀s c∈float32, f32_finite (s +ᶠ₃₂ c) ⇒ sum2_state⟨l,f32_value s,f32_value c⟩ ⇒
    compensated⟨l,f32_value (s +ᶠ₃₂ c)⟩ = fun l s c h state {
  f32_add_left s c {}; f32_add_right s c {}; use bounds32 {}; let n = bits32 {}; let r = f32_value (s +ᶠ₃₂ c);
  let m = l.count; let a = l.size; let t = l.total; let vs = f32_value s; let vc = f32_value c; let y = vs + vc;
  let k = state.q; let q = k.total; let er = state.errors; let e = er.e; let es = er.state; let mn = state.main;
  use state.exact; use es.error; use es.bound; use mn.bound;
  // the distance of s + c to t is the one of c to q
  add_commutative vs vc; add_commutative vs q; sub_common vc q vs; let d = abs (y - t); show d ≤ₙ e;
  f32_add_bound s c {};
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

val rec sum2_from_error : ∀n∈uint64, ∀x∈family32⟨n⟩, ∀o, ∀k∈sized64⟨o⟩, u64_leq k.int n ⇒ ∀s c∈float32, ∀l∈sums,
    f32_finite (f32_sum2_from n x k {} s c) ⇒ sum2_state⟨l,f32_value s,f32_value c⟩ ⇒
    compensated⟨add_values n x k {} l,f32_value (f32_sum2_from n x k {} s c)⟩ = fun n x k h s c l hf state {
  let i = k.int; let v = x i; let f = sum2_finite n x k {} s c {}; use f.sum; use f.next;
  let w = f32_value v; let aw = abs w; let st = f32_sum2_step l s v c f state; two_sum_result s v;
  let r = f32_two_sum s v; let s1 = r.sum; let c1 = c +ᶠ₃₂ r.error; let m = l.count; add_n_zero m; to_nat_zero;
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

val f32_sum2_error : ∀n∈uint64, ∀x∈family32⟨n⟩, f32_finite (f32_sum2 n x) ⇒
    compensated⟨exact_sums n x,f32_value (f32_sum2 n x)⟩ = fun n x h {
  use leq_refl64 n; zero_value32 {}; mul_n_zero (bits32 {}); use bounds32 {};
  let empty : sum_state32⟨no_term,Zero,0⟩ = exact_state Zero 0 {};
  let state : sum2_state⟨no_term,f32_value 0f32,f32_value 0f32⟩ =
    { q = no_term, exact = {}, main = empty, errors = { e = 0, state = empty } };
  let k = sized n; show u64_leq k.int n;
  let r = sum2_from_error n x k {} 0f32 0f32 no_term {} state; use r.main; use r.second;
  all_values n x;
  { e = r.e, main = {}, second = {} }
}

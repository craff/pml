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

// If the result is finite, all the numbers are finite.
val rec sum_finite : ∀n∈uint64, ∀x∈family32⟨n⟩, ∀o, ∀k∈sized64⟨o⟩, ∀h∈u64_leq k.int n, ∀acc∈float32,
    f32_finite (f32_sum_from n x k h acc) ⇒ f32_finite (acc +ᶠ₃₂ x k.int) = fun n x k h acc hf {
  let i = k.int; let v = x i; let s = acc +ᶠ₃₂ v;
  case k {
    0u64     → qed
    p + 1u64 → use pred_leq i n {} {}; sum_finite n x p {} s {}; let w = x p.int; f32_add_left s w {}
  }
}

type sum_state32⟨m:τ,s:τ,t:τ,e:τ,a:τ⟩ = sum_state⟨largest32 {},m,s,t,e,a⟩
type sum_error32⟨m:τ,s:τ,t:τ,a:τ⟩ = ∃e, { e : e∈nat ; state : sum_state32⟨m,s,t,e,a⟩ }

val f32_sum_step : ∀m e a∈nat, ∀s x∈float32, ∀t∈int, f32_finite (s +ᶠ₃₂ x) ⇒ sum_state32⟨m,f32_value s,t,e,a⟩ ⇒
    sum_error32⟨S[m],f32_value (s +ᶠ₃₂ x),t + f32_value x,a +ₙ abs (f32_value x)⟩ = fun m e a s x t h state {
  f32_add_left s x {}; f32_add_right s x {}; let r = s +ᶠ₃₂ x;
  let vs = f32_value s; let vx = f32_value x; let vr = f32_value r;
  let e2 = e +ₙ abs (vr - (vs + vx)); let t2 = t + vx; let a2 = a +ₙ abs vx;
  let state : sum_state32⟨S[m],vr,t2,e2,a2⟩ =
    sum_step (format32 {}) (last32 {}) m e a vs t vx vr state (f32_number s {}) (f32_add_rounding s x {} {} {});
  { e = e2, state = state }
}

val rec sum_from_error : ∀n∈uint64, ∀x∈family32⟨n⟩, ∀o, ∀k∈sized64⟨o⟩, ∀h∈u64_leq k.int n, ∀acc∈float32,
    ∀m a e∈nat, ∀t∈int, f32_finite (f32_sum_from n x k h acc) ⇒ sum_state32⟨m,f32_value acc,t,e,a⟩ ⇒
    sum_error32⟨S[m +ₙ to_nat k.int],f32_value (f32_sum_from n x k h acc),t + values n x k h,a +ₙ sizes n x k h⟩ =
  fun n x k h acc m a e t hf state {
    let i = k.int; let v = x i; let s = acc +ᶠ₃₂ v; sum_finite n x k h acc {}; let w = f32_value v; let aw = abs w;
    let r = f32_sum_step m e a acc v t {} state; add_n_zero m; to_nat_zero;
    let t2 = t + w; let a2 = a +ₙ aw;
    case k {
      0u64     → eq_zero64 i {}; r
      p + 1u64 →
        use pred_leq i n {} {}; use dec64 i {}; let j = to_nat p.int; add_n_succ m j;
        let ts = values n x p {}; let as = sizes n x p {};
        add_associative t w ts; add_assoc2 a aw as;
        sum_from_error n x p {} s S[m] a2 r.e t2 {} r.state
    }
  }

// The value of the sum, and the sum of the absolute values.
val exact_sum : ∀n∈uint64, family32⟨n⟩ ⇒ int = fun n x { use leq_refl64 n; values n x (sized n) {} }
val absolute_sum : ∀n∈uint64, family32⟨n⟩ ⇒ nat = fun n x { use leq_refl64 n; sizes n x (sized n) {} }

val pow2_zero_mul : ∀e∈nat, 0 *ₙ pow2 e ≡ 0 = fun e { let g = pow2 e; qed }
val zero_value32 : {} ⇒ f32_value 0f32 ≡ Zero = fun _ { to_nat_zero; pow2_zero_mul (to_nat (f32_parts 0f32).exponent) }

// The error is at most 2^-24 * (n + 1) * (|x 0| + ... + |x n|), for the n + 1 additions.
val f32_sum_error : ∀n∈uint64, ∀x∈family32⟨n⟩, f32_finite (f32_sum n x) ⇒
    S[largest32 {}] *ₙ abs (f32_value (f32_sum n x) - exact_sum n x) ≤ₙ S[to_nat n] *ₙ absolute_sum n x =
  fun n x h {
    use leq_refl64 n; zero_value32 {}; let b = S[largest32 {}]; mul_n_zero b;
    let r = sum_from_error n x (sized n) {} 0f32 0 0 0 Zero {} { error = {}, size = {}, bound = {} };
    let st = r.state; use st.error; use st.bound; let d = abs (f32_value (f32_sum n x) - exact_sum n x);
    leq_refl b; leq_mul b d b r.e {} {};
    leq_trans (b *ₙ d) (b *ₙ r.e) (S[to_nat n] *ₙ absolute_sum n x) {} {}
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

// The state of the loop: s + q is the exact sum t, where q is the exact sum of the errors, and c is
// the computed one.
type sum2_state⟨m:τ,s:τ,c:τ,t:τ,a:τ⟩ = ∃q e e2, { q : q∈int ; e : e∈nat ; e2 : e2∈nat ; exact : s + q ≡ t
  ; main : sum_state32⟨m,s,t,e,a⟩ ; errors : sum_state32⟨m,c,q,e2,e⟩ }

val f32_sum2_step : ∀m a∈nat, ∀s x c∈float32, ∀t∈int, finite_step⟨s,x,c⟩ ⇒
    sum2_state⟨m,f32_value s,f32_value c,t,a⟩ ⇒
    sum2_state⟨S[m],f32_value (s +ᶠ₃₂ x),f32_value (c +ᶠ₃₂ (f32_two_sum s x).error),t + f32_value x,
               a +ₙ abs (f32_value x)⟩ = fun m a s x c t f state {
  use f.sum; use f.error; use f.next; use state.exact; let r = s +ᶠ₃₂ x; let v = r -ᶠ₃₂ s; let d = (f32_two_sum s x).error;
  let left = s -ᶠ₃₂ (r -ᶠ₃₂ v); let right = x -ᶠ₃₂ v; f32_add_right left right {}; f32_sub_left x v {}; f32_sub_right x v {};
  f32_add_left s x {}; f32_add_right s x {};
  let ex = f32_two_sum_exact s x {} {} {} {}; use ex.value;
  let vs = f32_value s; let vx = f32_value x; let vr = f32_value r; let vd = f32_value d;
  let q = state.q; let e = state.e;
  let q2 = q + vd; let t2 = t + vx; let a2 = a +ₙ abs vx; abs_sub vr (vs + vx); let e1 = e +ₙ abs vd;
  // the exact sum: r + (q + ((s + x) - r)) = (s + q) + x
  show vr + q2 ≡ t2 using move_error vr q vs vx;
  let main : sum_state32⟨S[m],vr,t2,e1,a2⟩ =
    sum_step (format32 {}) (last32 {}) m e a vs t vx vr state.main (f32_number s {}) (f32_add_rounding s x {} {} {});
  let next = f32_sum_step m state.e2 e c d q {} state.errors;
  { q = q2, e = e1, e2 = next.e, exact = {}, main = main, errors = next.state }
}

// The error of the result [r]: |r - t| ≤ u * |t| + (1 + u) * e and e ≤ m^2 * u^2 * a, where u = 2^-24.
type compensated⟨m:τ,r:τ,t:τ,a:τ⟩ = ∃e, { e : e∈nat
  ; main : S[largest32 {}] *ₙ abs (r - t) ≤ₙ abs t +ₙ S[S[largest32 {}]] *ₙ e
  ; second : S[largest32 {}] *ₙ (S[largest32 {}] *ₙ e) ≤ₙ m *ₙ (m *ₙ a) }

val sum2_end : ∀m a∈nat, ∀s c∈float32, ∀t∈int, f32_finite (s +ᶠ₃₂ c) ⇒ sum2_state⟨m,f32_value s,f32_value c,t,a⟩ ⇒
    compensated⟨m,f32_value (s +ᶠ₃₂ c),t,a⟩ = fun m a s c t h state {
  f32_add_left s c {}; f32_add_right s c {}; let b = largest32 {}; let n = S[b]; let r = f32_value (s +ᶠ₃₂ c);
  let vs = f32_value s; let vc = f32_value c; let q = state.q; let e = state.e2; let y = vs + vc;
  let er = state.errors; let mn = state.main; use state.exact; use er.error; use er.bound; use mn.bound;
  // the distance of s + c to t is the one of c to q
  add_commutative vs vc; add_commutative vs q; sub_common vc q vs; let d = abs (y - t); show d ≤ₙ e;
  addition_error (format32 {}) (last32 {}) r y (f32_add_rounding s c {} {} {});
  triangle r y t; leq_refl n; let p = abs (r - y); let k = abs (r - t);
  leq_refl p; leq_add p d p e {} {}; leq_trans k (p +ₙ d) (p +ₙ e) {} {}; leq_mul n k n (p +ₙ e) {} {};
  mul_dist_l n p e;
  triangle y t Zero; sub_zero_right y; sub_zero_right t; let at = abs t; leq_refl at;
  leq_add d at e at {} {}; leq_trans (abs y) (d +ₙ at) (e +ₙ at) {} {};
  leq_trans (n *ₙ p) (abs y) (e +ₙ at) {} {}; let ne = n *ₙ e; leq_refl ne;
  leq_add (n *ₙ p) ne (e +ₙ at) ne {} {}; leq_trans (n *ₙ k) (n *ₙ p +ₙ ne) ((e +ₙ at) +ₙ ne) {} {};
  add_comm e at; add_assoc2 at e ne;
  // n * (n * e) ≤ n * (m * e1) = m * (n * e1) ≤ m * (m * a)
  let e1 = state.e; leq_mul n ne n (m *ₙ e1) {} {}; exchange n m e1; leq_refl m;
  leq_mul m (n *ₙ e1) m (m *ₙ a) {} {}; leq_trans (n *ₙ ne) (n *ₙ (m *ₙ e1)) (m *ₙ (m *ₙ a)) {} {};
  { e = e, main = {}, second = {} }
}

val rec sum2_from_error : ∀n∈uint64, ∀x∈family32⟨n⟩, ∀o, ∀k∈sized64⟨o⟩, ∀h∈u64_leq k.int n, ∀s c∈float32,
    ∀m a∈nat, ∀t∈int, f32_finite (f32_sum2_from n x k h s c) ⇒ sum2_state⟨m,f32_value s,f32_value c,t,a⟩ ⇒
    compensated⟨S[m +ₙ to_nat k.int],f32_value (f32_sum2_from n x k h s c),t + values n x k h,a +ₙ sizes n x k h⟩ =
  fun n x k h s c m a t hf state {
    let i = k.int; let v = x i; let f = sum2_finite n x k h s c {}; use f.sum; use f.next;
    let w = f32_value v; let aw = abs w; let st = f32_sum2_step m a s v c t f state; two_sum_result s v;
    let r = f32_two_sum s v; let s1 = r.sum; let c1 = c +ᶠ₃₂ r.error; add_n_zero m; to_nat_zero;
    let t2 = t + w; let a2 = a +ₙ aw;
    case k {
      0u64     → eq_zero64 i {}; sum2_end S[m] a2 s1 c1 t2 {} st
      p + 1u64 →
        use pred_leq i n {} {}; use dec64 i {}; let j = to_nat p.int; add_n_succ m j;
        let ts = values n x p {}; let as = sizes n x p {}; add_associative t w ts; add_assoc2 a aw as;
        sum2_from_error n x p {} s1 c1 S[m] a2 t2 {} st
    }
  }

val f32_sum2_error : ∀n∈uint64, ∀x∈family32⟨n⟩, f32_finite (f32_sum2 n x) ⇒
    compensated⟨S[to_nat n],f32_value (f32_sum2 n x),exact_sum n x,absolute_sum n x⟩ = fun n x h {
  use leq_refl64 n; zero_value32 {}; mul_n_zero S[largest32 {}];
  let empty : sum_state32⟨0,Zero,Zero,0,0⟩ = { error = {}, size = {}, bound = {} };
  let state : sum2_state⟨0,f32_value 0f32,f32_value 0f32,Zero,0⟩ =
    { q = Zero, e = 0, e2 = 0, exact = {}, main = empty, errors = empty };
  let k = sized n; show u64_leq k.int n;
  let r = sum2_from_error n x k {} 0f32 0f32 0 0 Zero {} state; use r.main; use r.second;
  let t = values n x k {}; let a = sizes n x k {};
  show exact_sum n x ≡ t; show absolute_sum n x ≡ a;
  { e = r.e, main = {}, second = {} }
}

// The error of a sum, for a format without its size: with u = 1 / (b + 1), the error of m additions
// is at most m * u * (|x1| + ... + |xm|). There is no term in u^2 and no condition on m: see
// S. M. Rump, Error estimation of floating-point summation and dot product, BIT, 2012.
include lib.bool
include lib.nat
include lib.uint64
include lib.uint64_order
include lib.nat_proofs
include lib.int
include lib.int_proofs
include lib.int_ring
include lib.int_abs
include lib.float_format
include lib.two_sum
include lib.relative_error

val leq_add_r : ∀a n∈nat, n ≤ₙ n +ₙ a = fun a n { leq_add_l a n; add_comm a n; qed }
val exchange : ∀m n c∈nat, m *ₙ (n *ₙ c) ≡ n *ₙ (m *ₙ c) = fun m n c {
  mul_assoc m n c; mul_assoc n m c; mul_comm m n; qed }

// Before the addition of [x], the result is [s] and the exact sum is [t]. The sum of the errors is [e]
// and the sum of the absolute values is [a].
type sum_state⟨b:τ,m:τ,s:τ,t:τ,e:τ,a:τ⟩ = { error : abs (s - t) ≤ₙ e ; size : abs t ≤ₙ a ; bound : S[b] *ₙ e ≤ₙ m *ₙ a }

val sum_step : ∀b h, format⟨b,h⟩ ⇒ ∀emax m e a∈nat, ∀s t x r∈int, sum_state⟨b,m,s,t,e,a⟩ ⇒
    number⟨b,emax,s⟩ ⇒ rounding⟨b,emax,r,s + x⟩ ⇒
    sum_state⟨b,S[m],r,t + x,e +ₙ abs (r - (s + x)),a +ₙ abs x⟩ =
  fun f emax m e a s t x r state ns rs {
    let b = f.b; let n = S[b]; let y = s + x; let d = abs (r - y); let c = abs x; use state.error; use state.size;
    use state.bound; leq_refl c; leq_refl d; leq_refl e; leq_refl a;
    // |r - (t + x)| ≤ d + |s - t|
    triangle r y (t + x); sub_common s t x; leq_add d (abs (s - t)) d e {} {}; add_comm d e;
    leq_trans (abs (r - (t + x))) (d +ₙ abs (s - t)) (e +ₙ d) {} {};
    abs_add t x; leq_add (abs t) c a c {} {}; leq_trans (abs (t + x)) (abs t +ₙ c) (a +ₙ c) {} {};
    mul_dist_l n e d; let u = m *ₙ a; let v = n *ₙ d; let w = a +ₙ c;
    show n *ₙ (e +ₙ d) ≤ₙ S[m] *ₙ w using {
      mul_dist_l m a c; let l = m *ₙ c;
      if n *ₙ c ≤ₙ a {
        // [s] is at the distance |x|
        let near = rs.near; near s ns; sub_add_right s x; abs_opp x; leq_refl n; leq_mul n d n c {} {};
        leq_trans v (n *ₙ c) a {} {}; leq_add (n *ₙ e) v u a {} {};
        leq_add_r c a; leq_add_r l u; leq_add a u w (u +ₙ l) {} {}; add_comm u a;
        leq_trans (n *ₙ e +ₙ v) (u +ₙ a) (w +ₙ (u +ₙ l)) {} {}
      } else {
        greater (n *ₙ c) a {}; succ_leq a a {}; leq_trans a S[a] (n *ₙ c) {} {};
        leq_refl m; leq_mul m a m (n *ₙ c) {} {}; leq_trans (n *ₙ e) u (m *ₙ (n *ₙ c)) {} {};
        exchange m n c; mul_comm n e; mul_comm n l; zero_leq b; cancel_mul n e l {} {};
        // |s + x| ≤ e + a + |x|
        addition_error f emax r y rs; triangle y (t + x) Zero; sub_zero_right y; sub_zero_right (t + x);
        leq_trans (abs (s - t)) e l {} {};
        leq_add (abs (s - t)) (abs (t + x)) l w {} {}; leq_trans (abs y) (abs (s - t) +ₙ abs (t + x)) (l +ₙ w) {} {};
        leq_trans v (abs y) (l +ₙ w) {} {}; leq_add (n *ₙ e) v u (l +ₙ w) {} {};
        add_assoc2 u l w; add_comm (u +ₙ l) w; qed
      }
    };
    { error = {}, size = {}, bound = {} }
  }

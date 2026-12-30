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

// What is known about a sum: the number of additions, the exact sum, and the sum of the absolute values.
type sums = { count : nat ; total : int ; size : nat }
val add_term : sums ⇒ int ⇒ sums = fun l x {
  { count = S[l.count], total = l.total + x, size = l.size +ₙ abs x } }

// The result is [s], and the sum of the errors is [e].
type sum_state⟨f:τ,l:τ,s:τ,e:τ⟩ = { error : abs (s - l.total) ≤ₙ e ; size : abs l.total ≤ₙ l.size
                                  ; bound : S[f.b] *ₙ e ≤ₙ l.count *ₙ l.size }

val sum_step : ∀f∈format, ∀l∈sums, ∀e∈nat, ∀s r∈float⟨f⟩, ∀x∈int, sum_state⟨f,l,value s,e⟩ ⇒
    rounding⟨f,value r,value s + x⟩ ⇒
    sum_state⟨f,add_term l x,value r,e +ₙ abs (value r - (value s + x))⟩ = fun f l e s r x state round {
  let b = f.b; let n = S[b]; let m = l.count; let t = l.total; let a = l.size; let vs = value s; let vr = value r;
  let y = vs + x; let d = abs (vr - y); let c = abs x; use state.error; use state.size;
  use state.bound; leq_refl c; leq_refl d; leq_refl e; leq_refl a;
  // |r - (t + x)| ≤ d + |s - t|
  triangle vr y (t + x); sub_common vs t x; leq_add d (abs (vs - t)) d e {} {}; add_comm d e;
  leq_trans (abs (vr - (t + x))) (d +ₙ abs (vs - t)) (e +ₙ d) {} {};
  abs_add t x; leq_add (abs t) c a c {} {}; leq_trans (abs (t + x)) (abs t +ₙ c) (a +ₙ c) {} {};
  mul_dist_l n e d; let u = m *ₙ a; let v = n *ₙ d; let w = a +ₙ c;
  show n *ₙ (e +ₙ d) ≤ₙ S[m] *ₙ w using {
    mul_dist_l m a c; let i = m *ₙ c;
    if n *ₙ c ≤ₙ a {
      // [s] is at the distance |x|
      let near = round.near; near s; sub_add_right vs x; abs_opp x; leq_refl n; leq_mul n d n c {} {};
      leq_trans v (n *ₙ c) a {} {}; leq_add (n *ₙ e) v u a {} {};
      leq_add_r c a; leq_add_r i u; leq_add a u w (u +ₙ i) {} {}; add_comm u a;
      leq_trans (n *ₙ e +ₙ v) (u +ₙ a) (w +ₙ (u +ₙ i)) {} {}
    } else {
      greater (n *ₙ c) a {}; succ_leq a a {}; leq_trans a S[a] (n *ₙ c) {} {};
      leq_refl m; leq_mul m a m (n *ₙ c) {} {}; leq_trans (n *ₙ e) u (m *ₙ (n *ₙ c)) {} {};
      exchange m n c; mul_comm n e; mul_comm n i; zero_leq b; cancel_mul n e i {} {};
      // |s + x| ≤ e + a + |x|
      addition_error f vr y round; triangle y (t + x) Zero; sub_zero_right y; sub_zero_right (t + x);
      leq_trans (abs (vs - t)) e i {} {};
      leq_add (abs (vs - t)) (abs (t + x)) i w {} {}; leq_trans (abs y) (abs (vs - t) +ₙ abs (t + x)) (i +ₙ w) {} {};
      leq_trans v (abs y) (i +ₙ w) {} {}; leq_add (n *ₙ e) v u (i +ₙ w) {} {};
      add_assoc2 u i w; let z = u +ₙ i; add_comm z w; let r1 = n *ₙ e +ₙ v; let r2 = u +ₙ (i +ₙ w);
      show n *ₙ (e +ₙ d) ≡ r1; show m *ₙ w ≡ z; show S[m] *ₙ w ≡ r2; qed
    }
  };
  { error = {}, size = {}, bound = {} }
}

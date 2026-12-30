// The relative error of one operation, for a format without its size (see two_sum.pml). The exact
// result is a fraction t / d: the addition has d = 1, the product of two numbers x and y has t = x * y
// and d is a power of 2, and the quotient of x by y has d = y.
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

//// The nearest integer //////////////////////////////////////////////////////

val sub_add_right : ∀m r∈int, m - (m + r) ≡ opp r = fun m r { add_commutative m r; sub_add r m; qed }

type division⟨a,d⟩ = ∃q r, { q : q∈nat ; r : r∈nat ; eq : a ≡ q *ₙ d +ₙ r ; small : S[r] ≤ₙ d }
val rec divide_nat : ∀d a∈nat, 1 ≤ₙ d ⇒ division⟨a,d⟩ = fun d a h {
  case a {
    Zero → { q = 0, r = 0, eq = {}, small = {} }
    S[p] →
      let c = divide_nat d p {}; let q = c.q; let r = c.r; use c.eq; use c.small; let m = q *ₙ d;
      add_n_succ m r;
      if S[S[r]] ≤ₙ d { { q = q, r = S[r], eq = {}, small = {} } } else {
        greater S[S[r]] d {}; leq_anti S[r] d {} {}; add_comm d m; add_n_zero S[m +ₙ r];
        { q = S[q], r = 0, eq = {}, small = {} } }
  }
}

// The nearest integer of t / d.
type closest⟨t,d⟩ = ∃m, { m : m∈int ; dist : abs (m * d - t) +ₙ abs (m * d - t) ≤ₙ d }
val closest_nat : ∀d a∈nat, 1 ≤ₙ d ⇒ closest⟨a,d⟩ = fun d a h {
  let c = divide_nat d a {}; let q = c.q; let r = c.r; use c.eq; use c.small; let m = q *ₙ d;
  mul_nat q d; add_nat m r; abs_nat r;
  if r +ₙ r ≤ₙ d {
    sub_add_right m r; abs_opp r; { m = q, dist = {} }
  } else {
    greater (r +ₙ r) d {}; leq_refl r; succ_leq r r {}; leq_trans r S[r] d {} {};
    let e = difference r d {}; let l = S[q] *ₙ d; mul_nat S[q] d; add_comm d m; add_nat m d; abs_nat e;
    add_comm e r; add_nat r e; add_nat (m +ₙ r) e; add_assoc2 m r e; add_sub_left (m +ₙ r) e;
    show abs (l - a) ≡ e;
    // e + e ≤ d = e + r, since d < r + r
    leq_refl d; succ_leq d d {}; leq_trans (e +ₙ r) S[d] (r +ₙ r) {} {}; cancel_same r e r {};
    leq_refl e; leq_add e e e r {} {};
    { m = S[q], dist = {} }
  }
}
val nearest_integer : ∀d∈nat, ∀t∈int, 1 ≤ₙ d ⇒ closest⟨t,d⟩ = fun d t h {
  let a = abs t; let c = closest_nat d a {}; let m = c.m; use c.dist;
  case sign t {
    Pos → { m = m, dist = {} }
    Neg → mul_opp_left m d; opp_sub (m * d) a; abs_opp (m * d - a); { m = opp m, dist = {} }
  }
}

//// A number close to a fraction ////////////////////////////////////////////

// A fraction t / d, which is not too large for the format.
type fraction⟨f:τ⟩ = ∃q, q∈((({ t : int ; d : nat } | 1 ≤ₙ q.d) | abs q.t +ₙ abs q.t ≤ₙ limit f *ₙ q.d))
// The distance of [z] to [q] is at most half of g / d.
type nearby⟨f:τ,q:τ,g:τ⟩ =
  ∃z, z∈(float⟨f⟩ | abs (value z * q.d - q.t) +ₙ abs (value z * q.d - q.t) ≤ₙ g)

val double_leq : ∀a c∈nat, a +ₙ a ≤ₙ S[c +ₙ c] ⇒ a ≤ₙ c = fun a c h {
  if a ≤ₙ c { qed } else {
    greater a c {}; leq_add S[c] S[c] a a {} {}; add_n_succ c c; let e = c +ₙ c;
    leq_trans S[S[e]] (a +ₙ a) S[e] {} {}; succ_absurd e {} } }

val scale_nat : ∀m∈int, ∀e d∈nat, (m * pow2 e) * d ≡ m * (pow2 e *ₙ d) = fun m e d {
  mul_associative m (pow2 e) d; mul_nat (pow2 e) d; qed }

// The exact result is after the last number.
val last_number : ∀f∈format, ∀q∈fraction⟨f⟩, f.b *ₙ (pow2 f.emax *ₙ q.d) ≤ₙ abs q.t ⇒
    nearby⟨f,q,pow2 f.emax *ₙ q.d⟩ = fun f q h {
  let b = f.b; let emax = f.emax; let t = q.t; let d = q.d; let p = pow2 emax;
  let g = p *ₙ d; let l = b *ₙ g; let c = toward l t {}; let r = abs (c - t);
  leq_refl b; leq_refl emax; abs_nat b; abs_opp b; mul_nat b g; mul_opp_left b g; mul_assoc (b +ₙ S[b]) p d;
  // 2 * r + 2 * l ≤ 2 * l + g
  swap4 r l; mul_dist_r b S[b] g; show S[b] *ₙ g ≡ g +ₙ l; add_assoc2 l g l; add_comm l g; add_assoc2 g l l;
  show (r +ₙ r) +ₙ (l +ₙ l) ≤ₙ g +ₙ (l +ₙ l);
  cancel_same (l +ₙ l) (r +ₙ r) g {};
  case sign c {
    Pos → scale_nat b emax d; { m = b, e = emax }
    Neg → scale_nat (opp b) emax d; { m = opp b, e = emax }
  }
}

// The distance is at most half of 2^e, if the exact result is at most (b + 1) * 2^e.
val at_exponent : ∀f∈format, ∀q∈fraction⟨f⟩, ∀e∈nat, e ≤ₙ f.emax ⇒
    abs q.t ≤ₙ S[f.b] *ₙ (pow2 e *ₙ q.d) ⇒ nearby⟨f,q,pow2 e *ₙ q.d⟩ = fun f q e he h {
  let b = f.b; let emax = f.emax; let t = q.t; let d = q.d;
  let p = pow2 e; let g = p *ₙ d; let n = S[b]; let a = abs t;
  pow2_pos e; leq_mul 1 1 p d {} {}; show 1 ≤ₙ g;
  let c = nearest_integer g t {}; let m = c.m; use c.dist; let k = abs m; let r = abs (m * g - t);
  // |m| ≤ b + 1, and 2 * (b + 1) * g ≤ 2 * |t| + g if this is an equality
  abs_mul m g; abs_nat g; let x = m * g; triangle x t Zero; sub_zero_right x; sub_zero_right t;
  let u = k *ₙ g; leq_add u u (r +ₙ a) (r +ₙ a) {} {}; swap4 r a;
  leq_same (a +ₙ a) (r +ₙ r) g {}; leq_trans (u +ₙ u) ((r +ₙ r) +ₙ (a +ₙ a)) (g +ₙ (a +ₙ a)) {} {};
  let w = n *ₙ g; leq_add a a w w {} {}; leq_refl g; leq_add g (a +ₙ a) g (w +ₙ w) {} {};
  leq_trans (u +ₙ u) (g +ₙ (a +ₙ a)) (g +ₙ (w +ₙ w)) {} {};
  mul_dist_r k k g; mul_dist_r n n g; show S[n +ₙ n] *ₙ g ≡ g +ₙ (w +ₙ w);
  cancel_mul g (k +ₙ k) S[n +ₙ n] {} {}; double_leq k n {};
  scale_nat m e d;
  if S[e] ≤ₙ emax { next_number f m e {} {} } else {
    greater S[e] emax {}; leq_anti e emax {} {};
    if k ≤ₙ b { { m = m, e = e } } else {
      greater k b {}; leq_anti k n {} {};
      // 2 * b * g ≤ 2 * |t|
      let l = b *ₙ g; show w ≡ g +ₙ l; swap4 g l; add_assoc2 g g (l +ₙ l);
      cancel_add g (g +ₙ (l +ₙ l)) (a +ₙ a) {}; leq_add_l g (l +ₙ l);
      leq_trans (l +ₙ l) (g +ₙ (l +ₙ l)) (a +ₙ a) {} {}; leq_double l a {};
      last_number f q {}
    }
  }
}

//// The relative error ///////////////////////////////////////////////////////

// The error [r] is at most t / (b + 1), or at most half of the smallest positive number.
type small_error⟨b:τ,t:τ,d:τ,r:τ⟩ = [ Relative of S[b] *ₙ r ≤ₙ abs t ; Small of r +ₙ r ≤ₙ d ]
type precise⟨f:τ,q:τ⟩ = ∃z, { z : z∈float⟨f⟩ ; error : small_error⟨f.b,q.t,q.d,abs (value z * q.d - q.t)⟩ }

val rec search : ∀f∈format, ∀q∈fraction⟨f⟩, ∀e∈nat, e ≤ₙ f.emax ⇒ abs q.t ≤ₙ S[f.b] *ₙ (pow2 e *ₙ q.d) ⇒
    precise⟨f,q⟩ = fun f q e he h {
  let t = q.t; let d = q.d; let n = S[f.b]; let a = abs t; let z = at_exponent f q e {} {};
  case e {
    Zero → add_n_zero d; { z = z, error = Small }
    S[p] →
      let g = pow2 p *ₙ d;
      if a ≤ₙ n *ₙ g { leq_refl p; succ_leq p p {}; leq_trans p S[p] f.emax {} {}; search f q p {} {} }
      else {
        greater a (n *ₙ g) {}; let w = n *ₙ g; leq_refl w; succ_leq w w {}; leq_trans w S[w] a {} {};
        let r = abs (value z * d - t); let p2 = pow2 p; mul_dist_r p2 p2 d; leq_double r g {};
        leq_refl n; leq_mul n r n g {} {}; leq_trans (n *ₙ r) w a {} {};
        { z = z, error = Relative }
      }
  }
}
val find_precise : ∀f∈format, ∀q∈fraction⟨f⟩, precise⟨f,q⟩ = fun f q {
  let b = f.b; let emax = f.emax; let n = S[b]; let p = pow2 emax; let g = p *ₙ q.d; let a = abs q.t; let w = n *ₙ g;
  mul_assoc (b +ₙ n) p q.d; leq_refl b; leq_refl emax; succ_leq b b {}; leq_refl n; leq_add b n n n {} {};
  leq_refl g; leq_mul (b +ₙ n) g (n +ₙ n) g {} {};
  mul_dist_r n n g; leq_trans (a +ₙ a) ((b +ₙ n) *ₙ g) (w +ₙ w) {} {}; leq_double a w {};
  search f q emax {} {} }

// [s] is the result of an operation whose exact value is t / d, and which does not overflow.
type fraction_rounding⟨f:τ,s:τ,t:τ,d:τ⟩ =
  { near : nearest_over⟨f,s,t,d⟩ ; bound : abs t +ₙ abs t ≤ₙ limit f *ₙ abs d }

val small_less : ∀b r r2∈nat, ∀t∈int, ∀d∈nat, r ≤ₙ r2 ⇒ small_error⟨b,t,d,r2⟩ ⇒ small_error⟨b,t,d,r⟩ =
  fun b r r2 t d h e {
    let n = S[b]; leq_refl n; leq_mul n r n r2 {} {}; leq_add r r r2 r2 {} {};
    case e {
      Relative → leq_trans (n *ₙ r) (n *ₙ r2) (abs t) {} {}; Relative
      Small    → leq_trans (r +ₙ r) (r2 +ₙ r2) d {} {}; Small
    }
  }
val rounding_error : ∀f∈format, ∀s t d∈int, 1 ≤ₙ abs d ⇒ fraction_rounding⟨f,s,t,d⟩ ⇒
    small_error⟨f.b,t,abs d,abs (s * d - t)⟩ = fun f s t d hd h {
  let b = f.b; let a = abs d; use h.bound; let c = find_precise f { t = t, d = a }; let near = h.near;
  let z = c.z; let vz = value z;
  case sign d {
    Pos → near z; small_less b (abs (s * d - t)) (abs (vz * d - t)) t a {} c.error
    Neg → near (opp_number f z); let y = opp vz;
          mul_opp_left vz (opp a); mul_opp_right vz a; opp_idempotent (vz * a);
          small_less b (abs (s * d - t)) (abs (y * d - t)) t a {} c.error
  }
}
// There is no small error for an addition.
val addition_error : ∀f∈format, ∀s t∈int, rounding⟨f,s,t⟩ ⇒ S[f.b] *ₙ abs (s - t) ≤ₙ abs t = fun f s t h {
  let b = f.b; mul_n_one (limit f); let one = 1; leq_refl one; use h.bound; let near = h.near;
  let c = find_precise f { t = t, d = one }; let vz = value c.z; mul_one_right vz; near c.z;
  let r = abs (s - t); let e = small_less b r (abs (vz - t)) t one {} c.error;
  case e {
    Relative → qed
    Small    → case r { Zero → mul_n_zero S[b]; zero_leq (abs t); qed
                      | S[p] → add_n_succ p p; let q = p +ₙ p; show (S[S[q]] ≤ₙ 1) ≡ false; ✂ }
  }
}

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

// The distance of [z] to t / d is at most half of [g] / d.
type nearby⟨b,emax,t,d,g⟩ = ∃z, { z : z∈int ; number : number⟨b,emax,z⟩
                               ; dist : abs (z * d - t) +ₙ abs (z * d - t) ≤ₙ g }

val double_leq : ∀a c∈nat, a +ₙ a ≤ₙ S[c +ₙ c] ⇒ a ≤ₙ c = fun a c h {
  if a ≤ₙ c { qed } else {
    greater a c {}; leq_add S[c] S[c] a a {} {}; add_n_succ c c; let e = c +ₙ c;
    leq_trans S[S[e]] (a +ₙ a) S[e] {} {}; succ_absurd e {} } }

val scale_nat : ∀m∈int, ∀e d∈nat, (m * pow2 e) * d ≡ m * (pow2 e *ₙ d) = fun m e d {
  mul_associative m (pow2 e) d; mul_nat (pow2 e) d; qed }

// The exact result is after the last number.
val last_number : ∀b emax d∈nat, ∀t∈int, b *ₙ (pow2 emax *ₙ d) ≤ₙ abs t ⇒
    abs t +ₙ abs t ≤ₙ (b +ₙ S[b]) *ₙ (pow2 emax *ₙ d) ⇒ nearby⟨b,emax,t,d,pow2 emax *ₙ d⟩ =
  fun b emax d t h1 h2 {
    let g = pow2 emax *ₙ d; let l = b *ₙ g; let c = toward l t {}; let r = abs (c - t);
    leq_refl b; leq_refl emax; abs_nat b; abs_opp b; mul_nat b g; mul_opp_left b g;
    // 2 * r + 2 * l ≤ 2 * l + g
    swap4 r l; mul_dist_r b S[b] g; show S[b] *ₙ g ≡ g +ₙ l; add_assoc2 l g l; add_comm l g; add_assoc2 g l l;
    show (r +ₙ r) +ₙ (l +ₙ l) ≤ₙ g +ₙ (l +ₙ l);
    cancel_same (l +ₙ l) (r +ₙ r) g {};
    case sign c {
      Pos → scale_nat b emax d; { z = b * pow2 emax, number = make_number b emax b emax {} {}, dist = {} }
      Neg → scale_nat (opp b) emax d;
            { z = opp b * pow2 emax, number = make_number b emax (opp b) emax {} {}, dist = {} }
    }
  }

// The distance is at most half of 2^e, if the exact result is at most (b + 1) * 2^e.
val at_exponent : ∀b h, format⟨b,h⟩ ⇒ ∀emax e d∈nat, ∀t∈int, 1 ≤ₙ d ⇒ e ≤ₙ emax ⇒
    abs t ≤ₙ S[b] *ₙ (pow2 e *ₙ d) ⇒ abs t +ₙ abs t ≤ₙ (b +ₙ S[b]) *ₙ (pow2 emax *ₙ d) ⇒
    nearby⟨b,emax,t,d,pow2 e *ₙ d⟩ =
  fun f emax e d t hd he h1 h2 {
    let b = f.b; let p = pow2 e; let g = p *ₙ d; let n = S[b]; let a = abs t;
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
    scale_nat m e d; let z = m * p;
    if S[e] ≤ₙ emax { { z = z, number = next_number f emax e m {} {}, dist = {} } } else {
      greater S[e] emax {}; leq_anti e emax {} {};
      if k ≤ₙ b { { z = z, number = make_number b emax m e {} {}, dist = {} } } else {
        greater k b {}; leq_anti k n {} {};
        // 2 * b * g ≤ 2 * |t|
        let l = b *ₙ g; show w ≡ g +ₙ l; swap4 g l; add_assoc2 g g (l +ₙ l);
        cancel_add g (g +ₙ (l +ₙ l)) (a +ₙ a) {}; leq_add_l g (l +ₙ l);
        leq_trans (l +ₙ l) (g +ₙ (l +ₙ l)) (a +ₙ a) {} {}; leq_double l a {};
        last_number b emax d t {} {}
      }
    }
  }

//// The relative error ///////////////////////////////////////////////////////

// The error [r] is at most t / (b + 1), or at most half of the smallest positive number.
type small_error⟨b:τ,t:τ,d:τ,r:τ⟩ = [ Relative of S[b] *ₙ r ≤ₙ abs t ; Small of r +ₙ r ≤ₙ d ]
type precise⟨b,emax,t,d⟩ = ∃z, { z : z∈int ; number : number⟨b,emax,z⟩
                               ; error : small_error⟨b,t,d,abs (z * d - t)⟩ }

val rec search : ∀b h, format⟨b,h⟩ ⇒ ∀emax d e∈nat, ∀t∈int, 1 ≤ₙ d ⇒ e ≤ₙ emax ⇒
    abs t ≤ₙ S[b] *ₙ (pow2 e *ₙ d) ⇒ abs t +ₙ abs t ≤ₙ (b +ₙ S[b]) *ₙ (pow2 emax *ₙ d) ⇒
    precise⟨b,emax,t,d⟩ = fun f emax d e t hd he h1 h2 {
  let b = f.b; let n = S[b]; let a = abs t; let c = at_exponent f emax e d t {} {} {} {}; let z = c.z; use c.dist;
  case e {
    Zero → add_n_zero d; { z = z, number = c.number, error = Small }
    S[p] →
      let g = pow2 p *ₙ d;
      if a ≤ₙ n *ₙ g { leq_refl p; succ_leq p p {}; leq_trans p S[p] emax {} {}; search f emax d p t {} {} {} {} }
      else {
        greater a (n *ₙ g) {}; let w = n *ₙ g; leq_refl w; succ_leq w w {}; leq_trans w S[w] a {} {};
        let r = abs (z * d - t); let p2 = pow2 p; mul_dist_r p2 p2 d; leq_double r g {};
        leq_refl n; leq_mul n r n g {} {}; leq_trans (n *ₙ r) w a {} {};
        { z = z, number = c.number, error = Relative }
      }
  }
}
val find_precise : ∀b h, format⟨b,h⟩ ⇒ ∀emax d∈nat, ∀t∈int, 1 ≤ₙ d ⇒
    abs t +ₙ abs t ≤ₙ (b +ₙ S[b]) *ₙ (pow2 emax *ₙ d) ⇒ precise⟨b,emax,t,d⟩ = fun f emax d t hd h {
  let b = f.b; let n = S[b]; let g = pow2 emax *ₙ d; let a = abs t; let w = n *ₙ g; leq_refl b; leq_refl emax;
  succ_leq b b {}; leq_refl n; leq_add b n n n {} {}; leq_refl g; leq_mul (b +ₙ n) g (n +ₙ n) g {} {};
  mul_dist_r n n g; leq_trans (a +ₙ a) ((b +ₙ n) *ₙ g) (w +ₙ w) {} {}; leq_double a w {};
  search f emax d emax t {} {} {} {} }

// [s] is the result of an operation whose exact value is t / d, and which does not overflow.
type fraction_rounding⟨b,emax,s,t,d⟩ =
  { near : ∀z∈int, number⟨b,emax,z⟩ ⇒ abs (s * d - t) ≤ₙ abs (z * d - t)
  ; bound : abs t +ₙ abs t ≤ₙ (b +ₙ S[b]) *ₙ (pow2 emax *ₙ abs d) }

val small_less : ∀b r r2∈nat, ∀t∈int, ∀d∈nat, r ≤ₙ r2 ⇒ small_error⟨b,t,d,r2⟩ ⇒ small_error⟨b,t,d,r⟩ =
  fun b r r2 t d h e {
    let n = S[b]; leq_refl n; leq_mul n r n r2 {} {}; leq_add r r r2 r2 {} {};
    case e {
      Relative → leq_trans (n *ₙ r) (n *ₙ r2) (abs t) {} {}; Relative
      Small    → leq_trans (r +ₙ r) (r2 +ₙ r2) d {} {}; Small
    }
  }
val rounding_error : ∀b h, format⟨b,h⟩ ⇒ ∀emax∈nat, ∀s t d∈int, 1 ≤ₙ abs d ⇒
    fraction_rounding⟨b,emax,s,t,d⟩ ⇒ small_error⟨b,t,abs d,abs (s * d - t)⟩ = fun f emax s t d hd h {
  let b = f.b; let a = abs d; let c = find_precise f emax a t {} h.bound; let z = c.z; let near = h.near;
  case sign d {
    Pos → near z c.number; small_less b (abs (s * d - t)) (abs (z * d - t)) t a {} c.error
    Neg → let y = opp z; near y (opp_number b emax z c.number);
          mul_opp_left z (opp a); mul_opp_right z a; opp_idempotent (z * a);
          small_less b (abs (s * d - t)) (abs (y * d - t)) t a {} c.error
  }
}
// There is no small error for an addition.
val addition_error : ∀b h, format⟨b,h⟩ ⇒ ∀emax∈nat, ∀s t∈int, rounding⟨b,emax,s,t⟩ ⇒
    S[b] *ₙ abs (s - t) ≤ₙ abs t = fun f emax s t h {
  let b = f.b; let g = pow2 emax; mul_n_one g; let one = 1; leq_refl one;
  let c = find_precise f emax one t {} h.bound; let z = c.z; mul_one_right z; let near = h.near; near z c.number;
  let r = abs (s - t); let e = small_less b r (abs (z - t)) t one {} c.error;
  case e {
    Relative → qed
    Small    → case r { Zero → mul_n_zero S[b]; zero_leq (abs t); qed
                      | S[p] → add_n_succ p p; let q = p +ₙ p; show (S[S[q]] ≤ₙ 1) ≡ false; ✂ }
  }
}

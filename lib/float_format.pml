// A format of floating point numbers, without its size: the numbers m * 2^e where |m| ≤ b and
// e ≤ emax. They are integers: the unit is the smallest positive number of the format.
include lib.bool
include lib.nat
include lib.uint64
include lib.uint64_order
include lib.nat_proofs
include lib.int
include lib.int_proofs
include lib.int_ring
include lib.int_abs

//// Natural numbers //////////////////////////////////////////////////////////

val rec cancel_add : ∀c a b∈nat, c +ₙ a ≤ₙ c +ₙ b ⇒ a ≤ₙ b = fun c a b h {
  case c { Zero → qed | S[c] → cancel_add c a b {} } }

// Two numbers are ordered, with their difference.
val rec difference : ∀a b∈nat, a ≤ₙ b ⇒ ∃d, d∈(nat | b ≡ d +ₙ a) = fun a b h {
  case a {
    Zero → add_n_zero b; b
    S[a] → case b {
      Zero → ✂
      S[b] → let d = difference a b {}; add_n_succ d a; d
    }
  }
}
val cancel_mul : ∀g a b∈nat, 1 ≤ₙ g ⇒ a *ₙ g ≤ₙ b *ₙ g ⇒ a ≤ₙ b = fun g a b hg h {
  if a ≤ₙ b { qed } else {
    not_leq_succ a b {};
    leq_refl g; leq_mul S[b] g a g {} {};
    leq_trans (S[b] *ₙ g) (a *ₙ g) (b *ₙ g) {} {};
    let c = b *ₙ g; add_comm g c; add_n_zero c; cancel_add c g 0 {};
    leq_trans 1 g 0 {} {}; ✂
  }
}

val rec pow2 : nat ⇒ nat = fun n { case n { Zero → 1 | S[n] → pow2 n +ₙ pow2 n } }
val rec pow2_add : ∀a b∈nat, pow2 (a +ₙ b) ≡ pow2 a *ₙ pow2 b = fun a b {
  case a {
    Zero → mul_one_n (pow2 b)
    S[a] → pow2_add a b; mul_dist_r (pow2 a) (pow2 a) (pow2 b); qed
  }
}
val rec pow2_pos : ∀n∈nat, 1 ≤ₙ pow2 n = fun n {
  case n {
    Zero → qed
    S[n] → pow2_pos n; let p = pow2 n; zero_leq p; leq_add 1 0 p p {} {}; qed
  }
}
// If b * 2^i ≤ b * 2^j, then i ≤ j.
val pow2_leq : ∀b i j∈nat, 1 ≤ₙ b ⇒ b *ₙ pow2 i ≤ₙ b *ₙ pow2 j ⇒ i ≤ₙ j = fun b i j hb h {
  if i ≤ₙ j { qed } else {
    not_leq_succ i j {};
    let d = difference S[j] i {};
    let p = pow2 j; let q = pow2 i;
    mul_comm b q; mul_comm b p; cancel_mul b q p {} {};
    pow2_add d S[j]; pow2_pos d; let t = p +ₙ p; leq_refl t; leq_mul 1 t (pow2 d) t {} {};
    mul_one_n t; leq_trans t q p {} {};
    add_n_zero p; cancel_add p p 0 {}; pow2_pos j; leq_trans 1 p 0 {} {}; ✂
  }
}

//// Integers /////////////////////////////////////////////////////////////////

val abs_sub : ∀m n∈int, abs (m - n) ≡ abs (n - m) = fun m n {
  show opp (n - m) ≡ m - n using {
    add_opp_opp n (opp m); opp_idempotent m; add_commutative (opp n) m };
  abs_opp (n - m); qed
}
// The differences with a common factor.
val sub_mul : ∀m n g∈int, m * g - n * g ≡ (m - n) * g = fun m n g {
  mul_dist_right m (opp n) g; mul_opp_left n g; qed }
val add_sub : ∀m n∈int, m - (m - n) ≡ n = fun m n {
  sub_associative2 m m n; add_inv m; qed }
val sub_add : ∀m n∈int, n - (m + n) ≡ opp m = fun m n {
  add_opp_opp m n; add_commutative (opp m) (opp n); add_associative n (opp n) (opp m); add_inv n; qed }

// If b ≤ |k|, there is a number c with the absolute value b, between 0 and k.
type between_zero⟨b,k⟩ = ∃c, c∈((int | abs c ≡ b) | abs (c - k) +ₙ b ≡ abs k)
val toward : ∀b∈nat, ∀k∈int, b ≤ₙ abs k ⇒ between_zero⟨b,k⟩ = fun b k h {
  let a = abs k; let d = difference b a {};
  add_nat d b; abs_nat b; abs_nat d;
  // b - (d + b) is the opposite of d
  sub_add d b; abs_opp d; abs_opp b;
  case sign k {
    Pos → b
    Neg →
      show opp b - opp a ≡ opp (b - a) using add_opp_opp b (opp a);
      abs_opp (b - a);
      opp b
  }
}

//// The format ///////////////////////////////////////////////////////////////

type number⟨b,emax,n⟩ = ∃m e, { m : m∈int ; e : e∈nat ; h : abs m ≤ₙ b ; he : e ≤ₙ emax ; eq : n ≡ m * pow2 e }

// [s] is one of the numbers of the format which are the nearest ones of the integer [t].
type nearest⟨b,emax,s,t⟩ = ∀z∈int, number⟨b,emax,z⟩ ⇒ abs (s - t) ≤ₙ abs (z - t)

val zero_number : ∀b emax∈nat, number⟨b,emax,Zero⟩ = fun b emax {
  zero_leq b; zero_leq emax; { m = Zero, e = 0, h = {}, he = {}, eq = {} } }

val make_number : ∀b emax∈nat, ∀m∈int, ∀e∈nat, abs m ≤ₙ b ⇒ e ≤ₙ emax ⇒ number⟨b,emax,m * pow2 e⟩ =
  fun b emax m e h1 h2 { { m = m, e = e, h = {}, he = {}, eq = {} } }

// The sum is k * g, where g is a power of 2. If |k| is larger than b, the result [s] is a multiple
// of g: otherwise its exponent would be smaller, and c * g would be closer.
val large_exponent : ∀b emax ex es∈nat, ∀k ms∈int, 1 ≤ₙ b ⇒ ex ≤ₙ emax ⇒ b ≤ₙ abs k ⇒ abs ms ≤ₙ b ⇒
    nearest⟨b,emax,ms * pow2 es,k * pow2 ex⟩ ⇒ ex ≤ₙ es =
  fun b emax ex es k ms hb hx hk hm near {
    let g = pow2 ex; let q = pow2 es; let s = ms * q; let t = k * g;
    let c = toward b k {}; let z = c * g;
    leq_refl b;
    near z (make_number b emax c ex {} {});
    sub_mul c k g; abs_mul (c - k) g; abs_mul k g; abs_mul ms q; abs_nat g; abs_nat q;
    let r = abs (c - k); let u = abs (s - t);
    // |t| ≤ |s| + |s - t|
    add_sub s t; abs_add s (opp (s - t)); abs_opp (s - t);
    let v = abs s; leq_refl v; leq_add v u v (r *ₙ g) {} {};
    leq_trans (abs t) (v +ₙ u) (v +ₙ r *ₙ g) {} {};
    mul_dist_r r b g; add_comm v (r *ₙ g);
    cancel_add (r *ₙ g) (b *ₙ g) v {};
    leq_refl q; leq_mul (abs ms) q b q {} {};
    leq_trans (b *ₙ g) v (b *ₙ q) {} {};
    pow2_leq b ex es {} {}
  }

// The case where the exponent of [x] is the smallest one.
val error_ordered : ∀b emax ex d es∈nat, ∀mx my ms∈int, 1 ≤ₙ b ⇒ ex ≤ₙ emax ⇒ es ≤ₙ emax ⇒ d +ₙ ex ≤ₙ emax ⇒
    abs mx ≤ₙ b ⇒ abs my ≤ₙ b ⇒ abs ms ≤ₙ b ⇒
    nearest⟨b,emax,ms * pow2 es,mx * pow2 ex + my * pow2 (d +ₙ ex)⟩ ⇒
    number⟨b,emax,(mx * pow2 ex + my * pow2 (d +ₙ ex)) - ms * pow2 es⟩ =
  fun b emax ex d es mx my ms hb hx hs hy hmx hmy hms near {
    let g = pow2 ex; let y = my * pow2 (d +ₙ ex); let x = mx * g; let s = ms * pow2 es; let t = x + y;
    let k = mx + my * pow2 d;
    show t ≡ k * g using {
      pow2_add d ex; mul_nat (pow2 d) g; mul_associative my (pow2 d) g; mul_dist_right mx (my * pow2 d) g };
    if abs k ≤ₙ b {
      // the sum is in the format, so the result is exact
      near t (make_number b emax k ex {} {});
      add_inv t; let u = s - t; abs_zero u {};
      show t - s ≡ Zero using { abs_sub t s; abs_zero (t - s) {} };
      zero_number b emax
    } else {
      not_leq_succ (abs k) b {}; leq_refl b; succ_leq b b {}; leq_trans b S[b] (abs k) {} {};
      large_exponent b emax ex es k ms {} {} {} {} near;
      let f = difference ex es {};
      let k1 = k - ms * pow2 f;
      show s ≡ (ms * pow2 f) * g using {
        pow2_add f ex; mul_nat (pow2 f) g; mul_associative ms (pow2 f) g };
      sub_mul k (ms * pow2 f) g;
      // [y] is at the distance |x|
      near y (make_number b emax my (d +ₙ ex) {} {});
      sub_add x y; abs_opp x; abs_sub s t;
      abs_mul k1 g; abs_mul mx g; abs_nat g;
      pow2_pos ex; cancel_mul g (abs k1) (abs mx) {} {};
      leq_trans (abs k1) (abs mx) b {} {};
      make_number b emax k1 ex {} {}
    }
  }

// The error of an addition is always in the format, when the result is not too large: it does not
// depend on what is done in the middle of two numbers.
val error_number : ∀b emax∈nat, ∀x y s∈int, 1 ≤ₙ b ⇒ number⟨b,emax,x⟩ ⇒ number⟨b,emax,y⟩ ⇒
    number⟨b,emax,s⟩ ⇒ nearest⟨b,emax,s,x + y⟩ ⇒ number⟨b,emax,(x + y) - s⟩ =
  fun b emax x y s hb nx ny ns near {
    use nx.h; use nx.he; use nx.eq; use ny.h; use ny.he; use ny.eq; use ns.h; use ns.he; use ns.eq;
    if nx.e ≤ₙ ny.e {
      let d = difference nx.e ny.e {};
      error_ordered b emax nx.e d ns.e nx.m ny.m ns.m {} {} {} {} {} {} {} near
    } else {
      let i = nx.e; let j = ny.e;
      not_leq_succ i j {}; leq_refl j; succ_leq j j {}; leq_trans j S[j] i {} {};
      let d = difference j i {};
      add_commutative x y;
      error_ordered b emax ny.e d ns.e ny.m nx.m ns.m {} {} {} {} {} {} {} near
    }
  }

// A format of floating point numbers, without its size: the numbers m * 2^e where |m| ≤ b and
// e ≤ emax. Their values are integers: the unit is the smallest positive number of the format.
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

// The mantissas are at most b = 2 * h - 1.
type bounds = { b : nat ; h : nat ; emax : nat }
type format = ∃f, f∈(((bounds | 1 ≤ₙ f.b) | S[f.b] ≡ f.h +ₙ f.h) | 8 ≤ₙ f.h)

type digits = { m : int ; e : nat }
val value : digits ⇒ int = fun x { x.m * pow2 x.e }

type float⟨f:τ⟩ = ∃x, x∈((digits | abs x.m ≤ₙ f.b) | x.e ≤ₙ f.emax)
// The integer [n] is in the format.
type number⟨f:τ,n:τ⟩ = ∃x, x∈(float⟨f⟩ | value x ≡ n)
// No number of the format is closer to the integer [t] than [s].
type nearest⟨f:τ,s:τ,t:τ⟩ = ∀z∈float⟨f⟩, abs (s - t) ≤ₙ abs (value z - t)
// The same thing for the fraction t / d.
type nearest_over⟨f:τ,s:τ,t:τ,d:τ⟩ = ∀z∈float⟨f⟩, abs (s * d - t) ≤ₙ abs (value z * d - t)

// An operation overflows when twice its exact result is at least this limit: the middle of the largest
// number and of the next one, without the limit of the exponent.
val limit : format ⇒ nat = fun f { (f.b +ₙ S[f.b]) *ₙ pow2 f.emax }

val zero_number : ∀f∈format, number⟨f,Zero⟩ = fun f {
  zero_leq f.b; zero_leq f.emax; { m = Zero, e = 0 } }

// The sum is k * g, where g is a power of 2. If |k| is larger than b, the result [s] is a multiple
// of g: otherwise its exponent would be smaller, and c * g would be closer.
val large_exponent : ∀f∈format, ∀k∈int, ∀e∈nat, ∀s∈float⟨f⟩, f.b ≤ₙ abs k ⇒ e ≤ₙ f.emax ⇒
    nearest⟨f,value s,k * pow2 e⟩ ⇒ e ≤ₙ s.e = fun f k e s hk he near {
  let b = f.b; let g = pow2 e; let q = pow2 s.e; let ms = s.m; let vs = ms * q; let t = k * g;
  let c = toward b k {}; leq_refl b;
  near { m = c, e = e };
  sub_mul c k g; abs_mul (c - k) g; abs_mul k g; abs_mul ms q; abs_nat g; abs_nat q;
  let r = abs (c - k); let u = abs (vs - t);
  // |t| ≤ |s| + |s - t|
  add_sub vs t; abs_add vs (opp (vs - t)); abs_opp (vs - t);
  let v = abs vs; leq_refl v; leq_add v u v (r *ₙ g) {} {};
  leq_trans (abs t) (v +ₙ u) (v +ₙ r *ₙ g) {} {};
  mul_dist_r r b g; add_comm v (r *ₙ g);
  cancel_add (r *ₙ g) (b *ₙ g) v {};
  leq_refl q; leq_mul (abs ms) q b q {} {};
  leq_trans (b *ₙ g) v (b *ₙ q) {} {};
  pow2_leq b e s.e {} {}
}

// The error of an addition is always in the format, when the result is not too large: it does not
// depend on what is done in the middle of two numbers. First, the exponent of [x] is the smallest one.
val error_ordered : ∀f∈format, ∀x y s∈float⟨f⟩, x.e ≤ₙ y.e ⇒ nearest⟨f,value s,value x + value y⟩ ⇒
    number⟨f,(value x + value y) - value s⟩ = fun f x y s h near {
  let b = f.b; let e = x.e; let g = pow2 e; let mx = x.m; let my = y.m; let ms = s.m;
  let vx = value x; let vy = value y; let vs = value s; let t = vx + vy;
  let d = difference e y.e {}; let k = mx + my * pow2 d;
  show t ≡ k * g using {
    pow2_add d e; mul_nat (pow2 d) g; mul_associative my (pow2 d) g; mul_dist_right mx (my * pow2 d) g };
  if abs k ≤ₙ b {
    // the sum is in the format, so the result is exact
    near { m = k, e = e };
    add_inv t; let u = vs - t; abs_zero u {};
    show t - vs ≡ Zero using { abs_sub t vs; abs_zero (t - vs) {} };
    zero_number f
  } else {
    not_leq_succ (abs k) b {}; leq_refl b; succ_leq b b {}; leq_trans b S[b] (abs k) {} {};
    large_exponent f k e s {} {} near;
    let i = difference e s.e {}; let c = ms * pow2 i;
    let k1 = k - c;
    show vs ≡ c * g using { pow2_add i e; mul_nat (pow2 i) g; mul_associative ms (pow2 i) g };
    sub_mul k c g;
    // [y] is at the distance |x|
    near y;
    sub_add vx vy; abs_opp vx; abs_sub vs t;
    abs_mul k1 g; abs_mul mx g; abs_nat g;
    pow2_pos e; cancel_mul g (abs k1) (abs mx) {} {};
    leq_trans (abs k1) (abs mx) b {} {};
    { m = k1, e = e }
  }
}
val error_number : ∀f∈format, ∀x y s∈float⟨f⟩, nearest⟨f,value s,value x + value y⟩ ⇒
    number⟨f,(value x + value y) - value s⟩ = fun f x y s near {
  let i = x.e; let j = y.e;
  if i ≤ₙ j { error_ordered f x y s {} near } else {
    not_leq_succ i j {}; leq_refl j; succ_leq j j {}; leq_trans j S[j] i {} {};
    let vx = value x; let vy = value y; add_commutative vx vy;
    error_ordered f y x s {} near
  }
}

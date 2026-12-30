// The error of an addition, computed with other additions, for a format without its size (see
// float_format.pml): Fast2Sum of Dekker, when |x| ≥ |y|, and 2Sum of Knuth and Møller, without
// condition. The proofs follow the ones in the Handbook of Floating-Point Arithmetic, by
// Jean-Michel Muller and others. They do not depend on the choice in the middle of two numbers.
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

//// Lemmas ///////////////////////////////////////////////////////////////////

val leq_same : ∀c a b∈nat, a ≤ₙ b ⇒ a +ₙ c ≤ₙ b +ₙ c = fun c a b h { leq_refl c; leq_add a c b c {} {} }
val cancel_same : ∀c a b∈nat, a +ₙ c ≤ₙ b +ₙ c ⇒ a ≤ₙ b = fun c a b h {
  add_comm a c; add_comm b c; cancel_add c a b {} }
val greater : ∀a b∈nat, (a ≤ₙ b) ≡ false ⇒ S[b] ≤ₙ a = fun a b h { not_leq_succ a b {} }

// Half of an integer, towards zero.
type middle⟨k⟩ = ∃c, { c : c∈int ; small : abs c +ₙ abs c ≤ₙ abs k ; dist : abs ((c + c) - k) ≤ₙ 1 }
type parity⟨n⟩ = ∃h, { h : h∈nat ; cases : [ Even of n ≡ h +ₙ h ; Odd of n ≡ S[h +ₙ h] ] }
val rec half_nat : ∀n∈nat, parity⟨n⟩ = fun n {
  case n {
    Zero → { h = 0, cases = Even }
    S[m] → case m {
      Zero → { h = 0, cases = Odd }
      S[p] → let r = half_nat p; let h = r.h; add_n_succ h h;
             case r.cases { Even → { h = S[h], cases = Even } | Odd → { h = S[h], cases = Odd } }
    }
  }
}
val opp_sub : ∀m n∈int, opp (m - n) ≡ opp m - opp n = fun m n { add_opp_opp m (opp n) }
val half_pos : ∀n∈nat, middle⟨n⟩ = fun n {
  let r = half_nat n; let h = r.h; let d = h +ₙ h; add_nat h h; abs_nat h; abs_nat n; leq_refl d;
  case r.cases {
    Even → add_inv n; zero_leq 1; { c = h, small = {}, dist = {} }
    Odd  → succ_leq d d {};
           show d - S[d] ≡ opp p1 using { add_nat 1 d; sub_add p1 d };
           leq_refl 1; { c = h, small = {}, dist = {} }
  }
}
val half : ∀k∈int, middle⟨k⟩ = fun k {
  let a = abs k; let r = half_pos a; let c = r.c; use r.small; use r.dist; abs_nat a;
  case sign k {
    Pos → { c = c, small = {}, dist = {} }
    Neg → abs_opp c; abs_opp a; add_opp_opp c c; opp_sub (c + c) a; abs_opp ((c + c) - a);
          { c = opp c, small = {}, dist = {} }
  }
}

val triangle : ∀a b c∈int, abs (a - c) ≤ₙ abs (a - b) +ₙ abs (b - c) = fun a b c {
  show (a - b) + (b - c) ≡ a - c using {
    add_associative a (opp b) (b - c); add_associative (opp b) b (opp c);
    add_commutative (opp b) b; add_inv b };
  abs_add (a - b) (b - c) }

//// The format and the rounding //////////////////////////////////////////////

// The mantissas are at most b = 2 * h - 1.
type format⟨b,h⟩ = { b : b∈nat ; h : h∈nat ; one : 1 ≤ₙ b ; double : S[b] ≡ h +ₙ h ; big : 8 ≤ₙ h }

// [s] is the result of an operation whose exact value is [t], and which does not overflow.
type rounding⟨b,emax,s,t⟩ =
  { number : number⟨b,emax,s⟩ ; near : nearest⟨b,emax,s,t⟩ ;
    bound : abs t +ₙ abs t ≤ₙ (b +ₙ S[b]) *ₙ pow2 emax }

val half_leq : ∀b h, format⟨b,h⟩ ⇒ h ≤ₙ b = fun f {
  let b = f.b; let h = f.h; use f.one; use f.double; use f.big;
  zero_leq 7; leq_trans 1 8 h {} {}; leq_refl h; leq_add 1 h h h {} {}; qed }

val sub_zero : ∀m n∈int, m - n ≡ Zero ⇒ m ≡ n = fun m n h {
  add_associative m (opp n) n; add_commutative (opp n) n; add_inv n; add_zero_right m; qed }

// The product of a number and of a power of 2.
val abs_scale : ∀m∈int, ∀e∈nat, abs (m * pow2 e) ≡ abs m *ₙ pow2 e = fun m e {
  abs_mul m (pow2 e); abs_nat (pow2 e); qed }
val double_scale : ∀m∈int, ∀e∈nat, m * pow2 S[e] ≡ (m + m) * pow2 e = fun m e {
  let g = pow2 e; add_nat g g; mul_dist_left m g g; mul_dist_right m m g; qed }
val scale_leq : ∀a c e∈nat, a *ₙ pow2 e ≤ₙ c *ₙ pow2 e ⇒ a ≤ₙ c = fun a c e h {
  pow2_pos e; cancel_mul (pow2 e) a c {} {} }
val leq_scale : ∀a c e∈nat, a ≤ₙ c ⇒ a *ₙ pow2 e ≤ₙ c *ₙ pow2 e = fun a c e h {
  let g = pow2 e; leq_refl g; leq_mul a g c g {} {} }
// The number m * 2^e with a smaller exponent.
val shift : ∀m∈int, ∀d e∈nat, m * pow2 (d +ₙ e) ≡ (m * pow2 d) * pow2 e = fun m d e {
  let p = pow2 d; let g = pow2 e; pow2_add d e; mul_nat p g; mul_associative m p g; qed }

// The mantissa may be b + 1 if the exponent is not the largest one.
val next_number : ∀b h, format⟨b,h⟩ ⇒ ∀emax e∈nat, ∀k∈int, abs k ≤ₙ S[b] ⇒ S[e] ≤ₙ emax ⇒
    number⟨b,emax,k * pow2 e⟩ = fun f emax e k h1 h2 {
  let b = f.b; let h = f.h; use f.double; leq_refl e; succ_leq e e {}; leq_trans e S[e] emax {} {};
  let a = abs k;
  if a ≤ₙ b { make_number b emax k e {} {} } else {
    greater a b {}; leq_anti a S[b] {} {}; half_leq f; abs_nat h; add_nat h h;
    case sign k {
      Pos → double_scale h e; make_number b emax h S[e] {} {}
      Neg → abs_opp h; add_opp_opp h h; double_scale (opp h) e; make_number b emax (opp h) S[e] {} {}
    }
  }
}

// An exact result.
val exact : ∀b emax∈nat, ∀s t∈int, rounding⟨b,emax,s,t⟩ ⇒ number⟨b,emax,t⟩ ⇒ s ≡ t = fun b emax s t r n {
  use r.number; let near = r.near;
  near t n; add_inv t; abs_zero (s - t) {}; sub_zero s t {} }

val succ_absurd : ∀a, ∀n∈nat, S[n] ≤ₙ n ⇒ a = fun n h {
  leq_refl n; add_n_zero n; add_n_succ n 0; cancel_add n 1 0 {}; ✂ }
val pow2_grows : ∀i j∈nat, i ≤ₙ j ⇒ pow2 i ≤ₙ pow2 j = fun i j h {
  let d = difference i j {}; pow2_add d i; pow2_pos d; let g = pow2 i; mul_one_n g;
  leq_scale 1 (pow2 d) i {} }

val sub_minus : ∀c t a∈int, c - (t - a) ≡ (a + c) - t = fun c t a {
  sub_associative2 c t a; add_associative c (opp t) a; add_commutative (opp t) a;
  add_associative c a (opp t); add_commutative c a; qed }

// The exact sum is k * 2^ex, where |k| > b: the exponent of the result is larger than [ex].
val coarse : ∀b h, format⟨b,h⟩ ⇒ ∀emax ex es∈nat, ∀k ms∈int, ex ≤ₙ emax ⇒ S[b] ≤ₙ abs k ⇒ abs ms ≤ₙ b ⇒
    rounding⟨b,emax,ms * pow2 es,k * pow2 ex⟩ ⇒ { exact : S[ex] ≤ₙ emax ; result : S[ex] ≤ₙ es } =
  fun f emax ex es k ms hx hk hm near {
    let b = f.b; let g = pow2 ex; let s = ms * pow2 es; let t = k * g; let a = abs k;
    abs_scale k ex;
    show S[ex] ≤ₙ emax using {
      if S[ex] ≤ₙ emax { qed } else {
        greater S[ex] emax {}; leq_anti ex emax {} {};
        use near.bound; mul_dist_r a a g; scale_leq (a +ₙ a) (b +ₙ S[b]) ex {};
        leq_add S[b] S[b] a a {} {}; leq_trans (S[b] +ₙ S[b]) (a +ₙ a) (b +ₙ S[b]) {} {};
        cancel_same S[b] S[b] b {}; succ_absurd b {}
      }
    };
    show S[ex] ≤ₙ es using {
      if S[ex] ≤ₙ es { qed } else {
        greater S[ex] es {};
        let c = toward S[b] k {}; leq_refl S[b]; let r = abs (c - k); let u = abs (s - t); let v = abs s;
        let near = near.near; near (c * g) (next_number f emax ex c {} {});
        sub_mul c k g; abs_scale (c - k) ex;
        // |t| ≤ |s| + |s - t|
        add_sub s t; abs_add s (opp (s - t)); abs_opp (s - t);
        abs_scale ms es; pow2_grows es ex {}; leq_mul (abs ms) (pow2 es) b g {} {};
        leq_add v u (b *ₙ g) (r *ₙ g) {} {};
        show v +ₙ u ≤ₙ b *ₙ g +ₙ r *ₙ g;
        show abs t ≤ₙ v +ₙ u;
        leq_trans (abs t) (v +ₙ u) (b *ₙ g +ₙ r *ₙ g) {} {};
        mul_dist_r b r g; scale_leq a (b +ₙ r) ex {}; add_comm b r;
        cancel_add r S[b] b {}; succ_absurd b {}
      }
    };
    { exact = {}, result = {} }
  }

//// The difference between the result and the largest term ///////////////////

// A mantissa and an exponent.
type parts⟨b,emax,m,e⟩ = { m : m∈int ; e : e∈nat ; h : abs m ≤ₙ b ; he : e ≤ₙ emax }

val leq_double : ∀a c∈nat, a +ₙ a ≤ₙ c +ₙ c ⇒ a ≤ₙ c = fun a c h {
  if a ≤ₙ c { qed } else {
    greater a c {}; leq_add S[c] S[c] a a {} {}; leq_trans (S[c] +ₙ S[c]) (a +ₙ a) (c +ₙ c) {} {};
    let d = c +ₙ c; add_n_succ c c; leq_refl d; succ_leq d d {}; leq_trans S[d] (S[c] +ₙ S[c]) d {} {};
    succ_absurd d {}
  }
}
val add_sub_left : ∀m n∈int, (m + n) - m ≡ n = fun m n {
  add_commutative m n; add_associative n m (opp m); add_inv m; add_zero_right n; qed }

// [x] and [y] have the same exponent.
val same_exponent : ∀b h, format⟨b,h⟩ ⇒ ∀emax e∈nat, ∀c mx my∈int, S[e] ≤ₙ emax ⇒
    abs mx ≤ₙ b ⇒ abs my ≤ₙ b ⇒ nearest⟨b,emax,(c + c) * pow2 e,(mx + my) * pow2 e⟩ ⇒
    number⟨b,emax,((c + c) - mx) * pow2 e⟩ =
  fun f emax e c mx my he hx hy near {
    let b = f.b; let k = mx + my; let l = c + c; let g = pow2 e; let r = half k; let m = r.c;
    abs_add mx my; leq_add (abs mx) (abs my) b b {} {};
    leq_trans (abs k) (abs mx +ₙ abs my) (b +ₙ b) {} {};
    use r.small; use r.dist; leq_trans (abs m +ₙ abs m) (abs k) (b +ₙ b) {} {}; leq_double (abs m) b {};
    double_scale m e; near ((m + m) * g) (make_number b emax m S[e] {} {});
    sub_mul l k g; sub_mul (m + m) k g; abs_scale (l - k) e; abs_scale ((m + m) - k) e;
    scale_leq (abs (l - k)) (abs ((m + m) - k)) e {}; leq_trans (abs (l - k)) (abs ((m + m) - k)) 1 {} {};
    triangle l k mx; add_sub_left mx my;
    leq_add (abs (l - k)) (abs my) 1 b {} {};
    leq_trans (abs (l - mx)) (abs (l - k) +ₙ abs my) S[b] {} {};
    next_number f emax e (l - mx) {} {}
  }

// The exponent of [x] is larger.
val larger_exponent : ∀b h, format⟨b,h⟩ ⇒ ∀emax d e∈nat, ∀c mx my∈int, d +ₙ S[e] ≤ₙ emax ⇒
    abs mx ≤ₙ b ⇒ abs my ≤ₙ b ⇒
    nearest⟨b,emax,c * pow2 S[e],mx * pow2 (d +ₙ S[e]) + my * pow2 e⟩ ⇒
    number⟨b,emax,c * pow2 S[e] - mx * pow2 (d +ₙ S[e])⟩ =
  fun f emax d e c mx my he hx hy near {
    let b = f.b; let i = S[e]; let s = c * pow2 i; let x = mx * pow2 (d +ₙ i); let y = my * pow2 e;
    let t = x + y; let l = c - mx * pow2 d; let a = abs l; let m = abs my;
    shift mx d i; sub_mul c (mx * pow2 d) (pow2 i);
    near x (make_number b emax mx (d +ₙ i) {} {});
    abs_sub x t; add_sub_left x y; triangle s t x; abs_scale my e; abs_scale l i;
    let v = m *ₙ pow2 e; leq_refl v; leq_add (abs (s - t)) v v v {} {};
    show a *ₙ pow2 i ≤ₙ v +ₙ v using leq_trans (abs (s - x)) (abs (s - t) +ₙ v) (v +ₙ v) {} {};
    let g = pow2 e; mul_dist_l a g g; mul_dist_r a a g; mul_dist_r m m g;
    scale_leq (a +ₙ a) (m +ₙ m) e {}; leq_double a m {}; leq_trans a m b {} {};
    leq_add_l d i; leq_trans i (d +ₙ i) emax {} {};
    make_number b emax l i {} {}
  }

val difference_ordered : ∀b h, format⟨b,h⟩ ⇒ ∀emax d e es∈nat, ∀mx my ms∈int, d +ₙ e ≤ₙ emax ⇒
    abs mx ≤ₙ b ⇒ abs my ≤ₙ b ⇒ abs ms ≤ₙ b ⇒
    rounding⟨b,emax,ms * pow2 es,mx * pow2 (d +ₙ e) + my * pow2 e⟩ ⇒
    number⟨b,emax,ms * pow2 es - mx * pow2 (d +ₙ e)⟩ =
  fun f emax d e es mx my ms he hx hy hs near {
    let b = f.b; let x = mx * pow2 (d +ₙ e); let y = my * pow2 e; let s = ms * pow2 es;
    let k = mx * pow2 d + my;
    shift mx d e; mul_dist_right (mx * pow2 d) my (pow2 e);
    leq_add_l d e; leq_trans e (d +ₙ e) emax {} {};
    if abs k ≤ₙ b {
      let t = x + y; show s ≡ t using exact b emax s t near (make_number b emax k e {} {});
      add_sub_left x y; show s - x ≡ y;
      make_number b emax my e {} {}
    } else {
      greater (abs k) b {};
      let c = coarse f emax e es k ms {} {} {} near; use c.exact; use c.result;
      let j = difference S[e] es {}; let l = ms * pow2 j; shift ms j S[e]; let near = near.near;
      case d {
        Zero → mul_one_right mx; double_scale l e; mul_dist_right mx my (pow2 e);
               sub_mul (l + l) mx (pow2 e);
               same_exponent f emax e l mx my {} {} {} near
        S[p] → add_n_succ p e; larger_exponent f emax p e l mx my {} {} {} near
      }
    }
  }

//// Fast2Sum /////////////////////////////////////////////////////////////////

val opp_number : ∀b emax∈nat, ∀n∈int, number⟨b,emax,n⟩ ⇒ number⟨b,emax,opp n⟩ = fun b emax n h {
  use h.h; use h.he; use h.eq; let m = h.m; mul_opp_left m (pow2 h.e); abs_opp m;
  make_number b emax (opp m) h.e {} {} }

// A number that is not larger than another one can have the same exponent.
val smaller_exponent : ∀b emax∈nat, ∀x y∈int, ∀nx∈number⟨b,emax,x⟩, number⟨b,emax,y⟩ ⇒
    abs y ≤ₙ abs x ⇒ ∃n, n∈(number⟨b,emax,y⟩ | n.e ≤ₙ nx.e) = fun b emax x y nx ny h {
  let i = nx.e; let j = ny.e; let m = ny.m; use nx.h; use nx.he; use nx.eq; use ny.eq;
  if j ≤ₙ i { ny } else {
    greater j i {}; leq_refl i; succ_leq i i {}; leq_trans i S[i] j {} {};
    let d = difference i j {}; let c = m * pow2 d; shift m d i;
    abs_scale c i; abs_scale nx.m i; scale_leq (abs c) (abs nx.m) i {}; leq_trans (abs c) (abs nx.m) b {} {};
    make_number b emax c i {} {}
  }
}

val difference_parts : ∀b h, format⟨b,h⟩ ⇒ ∀emax∈nat, ∀x y s∈int, ∀nx∈number⟨b,emax,x⟩, ∀ny∈number⟨b,emax,y⟩,
    ny.e ≤ₙ nx.e ⇒ rounding⟨b,emax,s,x + y⟩ ⇒ number⟨b,emax,s - x⟩ = fun f emax x y s nx ny h near {
  let ns = near.number; let d = difference ny.e nx.e {};
  use nx.h; use nx.he; use nx.eq; use ny.h; use ny.eq; use ns.h; use ns.eq;
  difference_ordered f emax d ny.e ns.e nx.m ny.m ns.m {} {} {} {} near
}
val fast_two_sum : ∀b h, format⟨b,h⟩ ⇒ ∀emax∈nat, ∀x y s∈int, number⟨b,emax,x⟩ ⇒ number⟨b,emax,y⟩ ⇒
    abs y ≤ₙ abs x ⇒ rounding⟨b,emax,s,x + y⟩ ⇒ number⟨b,emax,s - x⟩ = fun f emax x y s nx ny h near {
  let n = smaller_exponent f.b emax x y nx ny {}; difference_parts f emax x y s nx n {} near }

//// 2Sum /////////////////////////////////////////////////////////////////////

val sub_zero_right : ∀m∈int, m - Zero ≡ m = fun m { add_zero_right m; qed }
val swap4 : ∀a c∈nat, (a +ₙ c) +ₙ (a +ₙ c) ≡ (a +ₙ a) +ₙ (c +ₙ c) = fun a c {
  add_assoc2 a c (a +ₙ c); add_assoc2 c a c; add_comm c a; add_assoc2 a c c; add_assoc2 a a (c +ₙ c); qed }
val two_mul : ∀g∈nat, 2 *ₙ g ≡ g +ₙ g = fun g { add_n_zero g; qed }
// If 2 * (b + r) ≤ 2 * b + 3, then r ≤ 1.
val mantissa_bound : ∀b r∈nat, (b +ₙ r) +ₙ (b +ₙ r) ≤ₙ 2 +ₙ (b +ₙ S[b]) ⇒ r ≤ₙ 1 = fun b r h {
  swap4 b r; let d = b +ₙ b; add_n_succ b b; add_n_succ d 2; add_n_succ d 1; add_n_succ d 0; add_n_zero d;
  let z = r +ₙ r; let y = b +ₙ r; show (d +ₙ z) ≤ₙ (d +ₙ 3); cancel_add d z 3 {};
  case r { Zero → qed | S[p] → case p { Zero → qed | S[q] → add_n_succ q S[q]; add_n_succ q q; let m = q +ₙ q;
      show z ≡ S[S[S[S[m]]]]; show (S[S[S[S[m]]]] ≤ₙ 3) ≡ false; ✂ } } }

val sub_common : ∀a c d∈int, (a + d) - (c + d) ≡ a - c = fun a c d {
  add_opp_opp c d; add_commutative (opp c) (opp d); add_associative a d (opp d + opp c);
  add_associative d (opp d) (opp c); add_inv d; qed }

val opp_minus : ∀m n∈int, opp (m - n) ≡ n - m = fun m n {
  opp_sub m n; opp_idempotent n; add_commutative (opp m) n; qed }
val left_error : ∀x s v∈int, v - (s - x) ≡ x - (s - v) = fun x s v {
  sub_associative2 v s x; sub_associative2 x s v; add_associative v (opp s) x; add_associative x (opp s) v;
  add_commutative (opp s) x; add_commutative (opp s) v; add_associative v x (opp s); add_associative x v (opp s);
  add_commutative x v; qed }
val error_distance : ∀x y s∈int, (s - x) - y ≡ s - (x + y) = fun x y s { sub_associative s x y; qed }
val eight : ∀g∈nat, 8 *ₙ g ≡ ((g +ₙ g) +ₙ (g +ₙ g)) +ₙ ((g +ₙ g) +ₙ (g +ₙ g)) = fun g {
  two_mul g; mul_dist_r 2 2 g; mul_dist_r 4 4 g; qed }

// Division by a power of 2: the error is at most 2^d.
type quotient⟨m,d⟩ = ∃j, { j : j∈int ; small : abs j ≤ₙ abs m ; dist : abs (j * pow2 d - m) ≤ₙ pow2 d }
val rec divide : ∀d∈nat, ∀m∈int, quotient⟨m,d⟩ = fun d m {
  case d {
    Zero → mul_one_right m; add_inv m; let a = abs m; leq_refl a; { j = m, small = {}, dist = {} }
    S[p] →
      let q = divide p m; let i = q.j; let r = half i; let c = r.c; use q.small; use q.dist; use r.small; use r.dist;
      let g = pow2 p; let a = abs c; leq_add_l a a; leq_trans a (a +ₙ a) (abs i) {} {};
      leq_trans a (abs i) (abs m) {} {};
      double_scale c p; let l = c + c; sub_mul l i g; abs_scale (l - i) p;
      leq_scale (abs (l - i)) 1 p {}; mul_one_n g;
      triangle (l * g) (i * g) m; leq_add (abs (l * g - i * g)) (abs (i * g - m)) g g {} {};
      leq_trans (abs (l * g - m)) (abs (l * g - i * g) +ₙ abs (i * g - m)) (g +ₙ g) {} {};
      { j = c, small = {}, dist = {} }
  }
}

// The exponent [e] of a number is at least [i], and its mantissa is large if e > i.
type normal⟨b,h,emax,i,n⟩ = ∃m e, { m : m∈int ; e : e∈nat ; h : abs m ≤ₙ b ; he : e +ₙ i ≤ₙ emax ;
  eq : n ≡ m * pow2 (e +ₙ i) ; cases : [ Zero of e ≡ 0 ; Large of h ≤ₙ abs m ] }
val rec normalize : ∀b h, format⟨b,h⟩ ⇒ ∀emax i e∈nat, ∀m∈int, abs m ≤ₙ b ⇒ e +ₙ i ≤ₙ emax ⇒
    normal⟨b,h,emax,i,m * pow2 (e +ₙ i)⟩ = fun f emax i e m hm he {
  let b = f.b; let h = f.h; let a = abs m;
  if h ≤ₙ a { { m = m, e = e, h = {}, he = {}, eq = {}, cases = Large } } else {
    case e {
      Zero → { m = m, e = 0, h = {}, he = {}, eq = {}, cases = Zero }
      S[p] →
        greater h a {}; use f.double; leq_add S[a] S[a] h h {} {}; add_n_succ a a;
        let l = a +ₙ a; leq_refl l; succ_leq l l {}; leq_trans l S[l] b {} {};
        abs_add m m; leq_trans (abs (m + m)) l b {} {};
        double_scale m (p +ₙ i); let q = p +ₙ i; leq_refl q; succ_leq q q {}; leq_trans q S[q] emax {} {};
        normalize f emax i p (m + m) {} {}
    }
  }
}

// If the exact sum is m * 2^e + r, where |r| ≤ 2^e, then the error is at most 2 * 2^e.
type candidate⟨b,emax,e,m⟩ = ∃c, { c : c∈int ; number : number⟨b,emax,c * pow2 e⟩ ; dist : abs (c - m) ≤ₙ 1 }
val find_candidate : ∀b h, format⟨b,h⟩ ⇒ ∀emax e∈nat, ∀m t∈int, e ≤ₙ emax ⇒ abs m ≤ₙ b +ₙ b ⇒
    abs (m * pow2 e - t) ≤ₙ pow2 e ⇒ abs t +ₙ abs t ≤ₙ (b +ₙ S[b]) *ₙ pow2 emax ⇒
    candidate⟨b,emax,e,m⟩ = fun f emax e m t he hm hd ht {
  let b = f.b; let g = pow2 e; let a = abs m;
  if S[e] ≤ₙ emax {
    let r = half m; let c = r.c; let n = abs c; use r.small; use r.dist;
    leq_trans (n +ₙ n) a (b +ₙ b) {} {}; leq_double n b {}; double_scale c e;
    { c = c + c, number = make_number b emax c S[e] {} {}, dist = {} }
  } else {
    greater S[e] emax {}; leq_anti e emax {} {};
    if a ≤ₙ b { add_inv m; zero_leq 1; { c = m, number = make_number b emax m e {} {}, dist = {} } } else {
      greater a b {}; leq_refl b; succ_leq b b {}; leq_trans b S[b] a {} {};
      let c = toward b m {};
      // |m| ≤ b + 1, since there is no overflow
      let u = abs t; triangle (m * g) t Zero; sub_zero_right (m * g); sub_zero_right t; abs_scale m e;
      leq_refl u; leq_add (abs (m * g - t)) u g u {} {};
      leq_trans (a *ₙ g) (abs (m * g - t) +ₙ u) (g +ₙ u) {} {};
      let v = a *ₙ g; leq_add v v (g +ₙ u) (g +ₙ u) {} {}; swap4 g u; let w = g +ₙ g; leq_refl w;
      leq_add w (u +ₙ u) w ((b +ₙ S[b]) *ₙ g) {} {};
      leq_trans (v +ₙ v) (w +ₙ (u +ₙ u)) (w +ₙ (b +ₙ S[b]) *ₙ g) {} {};
      mul_dist_r a a g; mul_dist_r 2 (b +ₙ S[b]) g; two_mul g; scale_leq (a +ₙ a) (2 +ₙ (b +ₙ S[b])) e {};
      let r = abs (c - m); add_comm r b; mantissa_bound b r {};
      leq_refl b; { c = c, number = make_number b emax c e {} {}, dist = {} }
    }
  }
}

// The exponent of [y] is larger: the error is at most 2 * 2^e, where [e] is this exponent.
val error_bound : ∀b h, format⟨b,h⟩ ⇒ ∀emax d i∈nat, ∀mx my s∈int, d +ₙ i ≤ₙ emax ⇒ abs mx ≤ₙ b ⇒
    abs my ≤ₙ b ⇒ rounding⟨b,emax,s,mx * pow2 i + my * pow2 (d +ₙ i)⟩ ⇒
    abs (s - (mx * pow2 i + my * pow2 (d +ₙ i))) ≤ₙ pow2 (d +ₙ i) +ₙ pow2 (d +ₙ i) =
  fun f emax d i mx my s he hx hy near {
    let b = f.b; let e = d +ₙ i; let g = pow2 e; let x = mx * pow2 i; let y = my * g; let t = x + y;
    let q = divide d mx; let j = q.j; use q.small; use q.dist;
    let m = j + my; abs_add j my; leq_trans (abs j) (abs mx) b {} {};
    leq_add (abs j) (abs my) b b {} {}; leq_trans (abs m) (abs j +ₙ abs my) (b +ₙ b) {} {};
    // m * 2^e - t is j * 2^e - x
    mul_dist_right j my g; let z = j * g; add_opp_opp x y; sub_common z x y;
    shift j d i; sub_mul (j * pow2 d) mx (pow2 i); abs_scale (j * pow2 d - mx) i;
    leq_scale (abs (j * pow2 d - mx)) (pow2 d) i {}; pow2_add d i;
    show abs (m * g - t) ≤ₙ g;
    let r = find_candidate f emax e m t {} {} {} near.bound; let c = r.c; use r.dist;
    let near = near.near; near (c * g) r.number;
    sub_mul c m g; abs_scale (c - m) e; leq_scale (abs (c - m)) 1 e {}; mul_one_n g;
    triangle (c * g) (m * g) t; leq_add (abs (c * g - m * g)) (abs (m * g - t)) g g {} {};
    leq_trans (abs (c * g - t)) (abs (c * g - m * g) +ₙ abs (m * g - t)) (g +ₙ g) {} {};
    leq_trans (abs (s - t)) (abs (c * g - t)) (g +ₙ g) {} {}
  }

// The difference of two close numbers is exact (Sterbenz).
val close_difference : ∀b emax∈nat, ∀x y∈int, number⟨b,emax,x⟩ ⇒ number⟨b,emax,y⟩ ⇒
    abs (x - y) ≤ₙ abs x ⇒ abs (x - y) ≤ₙ abs y ⇒ number⟨b,emax,x - y⟩ = fun b emax x y nx ny h1 h2 {
  let i = nx.e; let j = ny.e; let m = nx.m; let n = ny.m;
  use nx.h; use nx.he; use nx.eq; use ny.h; use ny.he; use ny.eq;
  if i ≤ₙ j {
    let d = difference i j {}; shift n d i; let c = m - n * pow2 d; sub_mul m (n * pow2 d) (pow2 i);
    abs_scale c i; abs_scale m i; scale_leq (abs c) (abs m) i {}; leq_trans (abs c) (abs m) b {} {};
    make_number b emax c i {} {}
  } else {
    greater i j {}; leq_refl j; succ_leq j j {}; leq_trans j S[j] i {} {};
    let d = difference j i {}; shift m d j; let c = m * pow2 d - n; sub_mul (m * pow2 d) n (pow2 j);
    abs_scale c j; abs_scale n j; scale_leq (abs c) (abs n) j {}; leq_trans (abs c) (abs n) b {} {};
    make_number b emax c j {} {}
  }
}

// For the results s of x + y and v of s - x, all the other operations are exact:
//   back = s - v,  left = x - back,  right = y - v,  and the error is left + right.
type exact_parts⟨b,emax,x,y,s,v⟩ = { back : number⟨b,emax,s - v⟩ ; left : number⟨b,emax,x - (s - v)⟩ ;
  right : number⟨b,emax,y - v⟩ ; total : (x - (s - v)) + (y - v) ≡ (x + y) - s }

val total : ∀x y s v∈int, (x - (s - v)) + (y - v) ≡ (x + y) - s = fun x y s v {
  sub_associative2 x s v; let d = x - s; add_associative d v (y - v);
  show v + (y - v) ≡ y using {
    add_commutative y (opp v); add_associative v (opp v) y; add_inv v };
  add_associative x (opp s) y; add_commutative (opp s) y; add_associative x y (opp s); qed }

// The case where s - x is exact.
val easy_two_sum : ∀b h, format⟨b,h⟩ ⇒ ∀emax∈nat, ∀x y s v∈int, number⟨b,emax,x⟩ ⇒ number⟨b,emax,y⟩ ⇒
    rounding⟨b,emax,s,x + y⟩ ⇒ rounding⟨b,emax,v,s - x⟩ ⇒ number⟨b,emax,s - x⟩ ⇒
    exact_parts⟨b,emax,x,y,s,v⟩ = fun f emax x y s v nx ny rs rv n {
  let b = f.b; let w = s - x; use f.one;
  show v ≡ w using exact b emax v w rv n;
  add_sub s x; show s - v ≡ x; add_inv x; total x y s v; show y - v ≡ (x + y) - s;
  { back = nx, left = zero_number b emax
  , right = error_number b emax x y s {} nx ny rs.number rs.near, total = {} }
}

val hard_two_sum : ∀b h, format⟨b,h⟩ ⇒ ∀emax d i es∈nat, ∀mx my ms v∈int,
    abs mx ≤ₙ b ⇒ abs my ≤ₙ b ⇒ abs ms ≤ₙ b ⇒ h ≤ₙ abs my ⇒ d +ₙ i ≤ₙ emax ⇒ i ≤ₙ es ⇒ es ≤ₙ emax ⇒
    rounding⟨b,emax,ms * pow2 es,mx * pow2 i + my * pow2 (d +ₙ i)⟩ ⇒
    rounding⟨b,emax,v,ms * pow2 es - mx * pow2 i⟩ ⇒
    exact_parts⟨b,emax,mx * pow2 i,my * pow2 (d +ₙ i),ms * pow2 es,v⟩ =
  fun f emax d i es mx my ms v hx hy hs hh he hi hes rs rv {
    let b = f.b; let h = f.h; let e = d +ₙ i; let g = pow2 e; use f.one;
    let x = mx * pow2 i; let y = my * g; let s = ms * pow2 es; let t = x + y; let w = s - x;
    leq_add_l d i; leq_trans i e emax {} {};
    let nx = make_number b emax mx i {} {}; let ny = make_number b emax my e {} {}; let nv = rv.number;
    let ox = opp_number b emax x nx;
    // back: the opposite of v - s
    let k = difference i es {}; mul_opp_left mx (pow2 i); abs_opp mx; use nv.h; use nv.eq;
    let back = difference_parts f emax s (opp x) v (make_number b emax ms es {} {}) ox {} rv;
    let back = opp_number b emax (v - s) back; opp_minus v s;
    // left: the opposite of the error of s - x
    let left = error_number b emax s (opp x) v {} (make_number b emax ms es {} {}) ox nv rv.near;
    let left = opp_number b emax (w - v) left; opp_minus w v; left_error x s v;
    // right: y and v are close
    error_bound f emax d i mx my s {} {} {} rs;
    let r = abs (s - t); error_distance x y s; abs_sub y w; abs_sub v w;
    let near = rv.near; near y ny;
    let a = abs (y - v); triangle y w v; let c = g +ₙ g;
    leq_trans (abs (v - w)) (abs (y - w)) c {} {};
    leq_add (abs (y - w)) (abs (w - v)) c c {} {}; leq_trans a (abs (y - w) +ₙ abs (w - v)) (c +ₙ c) {} {};
    let u = abs y; abs_scale my e; use f.big; leq_trans 8 h (abs my) {} {}; leq_scale 8 (abs my) e {};
    eight g; leq_add a a (c +ₙ c) (c +ₙ c) {} {}; leq_trans (a +ₙ a) ((c +ₙ c) +ₙ (c +ₙ c)) u {} {};
    leq_add_l a a; leq_trans a (a +ₙ a) u {} {};
    let z = abs v; triangle y v Zero; sub_zero_right y; sub_zero_right v;
    leq_trans (a +ₙ a) u (a +ₙ z) {} {}; cancel_add a a z {};
    let right = close_difference b emax y v ny nv {} {};
    total x y s v;
    { back = back, left = left, right = right, total = {} }
  }

val two_sum : ∀b h, format⟨b,h⟩ ⇒ ∀emax∈nat, ∀x y s v∈int, number⟨b,emax,x⟩ ⇒ number⟨b,emax,y⟩ ⇒
    rounding⟨b,emax,s,x + y⟩ ⇒ rounding⟨b,emax,v,s - x⟩ ⇒ exact_parts⟨b,emax,x,y,s,v⟩ =
  fun f emax x y s v nx ny rs rv {
    let b = f.b; let i = nx.e; let j = ny.e; let ns = rs.number; let mx = nx.m; let ms = ns.m; let es = ns.e;
    use nx.h; use nx.he; use nx.eq; use ny.h; use ny.he; use ny.eq; use ns.h; use ns.he; use ns.eq;
    if j ≤ₙ i {
      easy_two_sum f emax x y s v nx ny rs rv (difference_parts f emax x y s nx ny {} rs)
    } else {
      greater j i {}; leq_refl i; succ_leq i i {}; leq_trans i S[i] j {} {};
      let d = difference i j {};
      let n = normalize f emax i d ny.m {} {}; let m = n.m; let p = n.e; use n.h; use n.he; use n.eq;
      case n.cases {
        Zero →
          let n = make_number b emax m i {} {}; leq_refl i;
          easy_two_sum f emax x y s v nx n rs rv (difference_parts f emax x y s nx n {} rs)
        Large →
          let k = mx + m * pow2 p; shift m p i; mul_dist_right mx (m * pow2 p) (pow2 i);
          if abs k ≤ₙ b {
            let t = x + y; show s ≡ t using exact b emax s t rs (make_number b emax k i {} {});
            add_sub_left x y; show s - x ≡ y;
            easy_two_sum f emax x y s v nx ny rs rv ny
          } else {
            greater (abs k) b {}; let c = coarse f emax i es k ms {} {} {} rs; use c.result;
            leq_trans i S[i] es {} {};
            hard_two_sum f emax p i es mx m ms v {} {} {} {} {} {} {} rs rv
          }
      }
    }
  }

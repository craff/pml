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

// [s] is the result of an operation whose exact value is [t], and which does not overflow.
type rounding⟨f:τ,s:τ,t:τ⟩ = { near : nearest⟨f,s,t⟩ ; bound : abs t +ₙ abs t ≤ₙ limit f }

val half_leq : ∀f∈format, f.h ≤ₙ f.b = fun f {
  let h = f.h; zero_leq 7; leq_trans 1 8 h {} {}; leq_refl h; leq_add 1 h h h {} {}; qed }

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

val value_scale : ∀x∈digits, abs (value x) ≡ abs x.m *ₙ pow2 x.e = fun x { abs_scale x.m x.e }

// The mantissa may be b + 1 if the exponent is not the largest one.
val next_number : ∀f∈format, ∀k∈int, ∀e∈nat, abs k ≤ₙ S[f.b] ⇒ S[e] ≤ₙ f.emax ⇒
    number⟨f,k * pow2 e⟩ = fun f k e h1 h2 {
  let b = f.b; let h = f.h; leq_refl e; succ_leq e e {}; leq_trans e S[e] f.emax {} {}; let a = abs k;
  if a ≤ₙ b { { m = k, e = e } } else {
    greater a b {}; leq_anti a S[b] {} {}; half_leq f; abs_nat h; add_nat h h;
    case sign k {
      Pos → double_scale h e; { m = h, e = S[e] }
      Neg → abs_opp h; add_opp_opp h h; double_scale (opp h) e; { m = opp h, e = S[e] }
    }
  }
}

// An exact result.
val exact : ∀f∈format, ∀s t∈int, nearest⟨f,s,t⟩ ⇒ number⟨f,t⟩ ⇒ s ≡ t = fun f s t near n {
  near n; add_inv t; abs_zero (s - t) {}; sub_zero s t {} }

val succ_absurd : ∀a, ∀n∈nat, S[n] ≤ₙ n ⇒ a = fun n h {
  leq_refl n; add_n_zero n; add_n_succ n 0; cancel_add n 1 0 {}; ✂ }
val pow2_grows : ∀i j∈nat, i ≤ₙ j ⇒ pow2 i ≤ₙ pow2 j = fun i j h {
  let d = difference i j {}; pow2_add d i; pow2_pos d; let g = pow2 i; mul_one_n g;
  leq_scale 1 (pow2 d) i {} }

val sub_minus : ∀c t a∈int, c - (t - a) ≡ (a + c) - t = fun c t a {
  sub_associative2 c t a; add_associative c (opp t) a; add_commutative (opp t) a;
  add_associative c a (opp t); add_commutative c a; qed }

// The exact sum is k * 2^e, where |k| > b: the exponent of the result is larger than [e].
val coarse : ∀f∈format, ∀k∈int, ∀e∈nat, ∀s∈float⟨f⟩, S[f.b] ≤ₙ abs k ⇒ e ≤ₙ f.emax ⇒
    rounding⟨f,value s,k * pow2 e⟩ ⇒ { exact : S[e] ≤ₙ f.emax ; result : S[e] ≤ₙ s.e } =
  fun f k e s hk he r {
    let b = f.b; let emax = f.emax; let g = pow2 e; let vs = value s; let t = k * g; let a = abs k;
    abs_scale k e;
    show S[e] ≤ₙ emax using {
      if S[e] ≤ₙ emax { qed } else {
        greater S[e] emax {}; leq_anti e emax {} {};
        use r.bound; mul_dist_r a a g; scale_leq (a +ₙ a) (b +ₙ S[b]) e {};
        leq_add S[b] S[b] a a {} {}; leq_trans (S[b] +ₙ S[b]) (a +ₙ a) (b +ₙ S[b]) {} {};
        cancel_same S[b] S[b] b {}; succ_absurd b {}
      }
    };
    show S[e] ≤ₙ s.e using {
      if S[e] ≤ₙ s.e { qed } else {
        let es = s.e; greater S[e] es {};
        let c = toward S[b] k {}; leq_refl S[b]; let r1 = abs (c - k); let u = abs (vs - t); let v = abs vs;
        let near = r.near; near (next_number f c e {} {});
        sub_mul c k g; abs_scale (c - k) e;
        // |t| ≤ |s| + |s - t|
        add_sub vs t; abs_add vs (opp (vs - t)); abs_opp (vs - t);
        value_scale s; pow2_grows es e {}; leq_mul (abs s.m) (pow2 es) b g {} {};
        leq_add v u (b *ₙ g) (r1 *ₙ g) {} {};
        show v +ₙ u ≤ₙ b *ₙ g +ₙ r1 *ₙ g;
        show abs t ≤ₙ v +ₙ u;
        leq_trans (abs t) (v +ₙ u) (b *ₙ g +ₙ r1 *ₙ g) {} {};
        mul_dist_r b r1 g; scale_leq a (b +ₙ r1) e {}; add_comm b r1;
        cancel_add r1 S[b] b {}; succ_absurd b {}
      }
    };
    { exact = {}, result = {} }
  }

//// The difference between the result and the largest term ///////////////////

val leq_double : ∀a c∈nat, a +ₙ a ≤ₙ c +ₙ c ⇒ a ≤ₙ c = fun a c h {
  if a ≤ₙ c { qed } else {
    greater a c {}; leq_add S[c] S[c] a a {} {}; leq_trans (S[c] +ₙ S[c]) (a +ₙ a) (c +ₙ c) {} {};
    let d = c +ₙ c; add_n_succ c c; leq_refl d; succ_leq d d {}; leq_trans S[d] (S[c] +ₙ S[c]) d {} {};
    succ_absurd d {}
  }
}
val add_sub_left : ∀m n∈int, (m + n) - m ≡ n = fun m n {
  add_commutative m n; add_associative n m (opp m); add_inv m; add_zero_right n; qed }

// The sum of [x] and [y] is rounded to a multiple of 2^(e+1), where [e] is the exponent of [y]. If [x]
// and [y] have the same exponent,
val same_exponent : ∀f∈format, ∀c∈int, ∀x y∈float⟨f⟩, x.e ≡ y.e ⇒ S[y.e] ≤ₙ f.emax ⇒
    nearest⟨f,c * pow2 S[y.e],value x + value y⟩ ⇒ number⟨f,c * pow2 S[y.e] - value x⟩ =
  fun f c x y h he near {
    let b = f.b; let e = y.e; let mx = x.m; let my = y.m; let k = mx + my; let l = c + c; let g = pow2 e;
    double_scale c e; mul_dist_right mx my g; let r = half k; let m = r.c;
    abs_add mx my; leq_add (abs mx) (abs my) b b {} {};
    leq_trans (abs k) (abs mx +ₙ abs my) (b +ₙ b) {} {};
    use r.small; use r.dist; leq_trans (abs m +ₙ abs m) (abs k) (b +ₙ b) {} {}; leq_double (abs m) b {};
    double_scale m e; near { m = m, e = S[e] };
    sub_mul l k g; sub_mul (m + m) k g; abs_scale (l - k) e; abs_scale ((m + m) - k) e;
    scale_leq (abs (l - k)) (abs ((m + m) - k)) e {}; leq_trans (abs (l - k)) (abs ((m + m) - k)) 1 {} {};
    triangle l k mx; add_sub_left mx my;
    leq_add (abs (l - k)) (abs my) 1 b {} {};
    leq_trans (abs (l - mx)) (abs (l - k) +ₙ abs my) S[b] {} {};
    sub_mul l mx g; next_number f (l - mx) e {} {}
  }

// and if the exponent of [x] is larger.
val larger_exponent : ∀f∈format, ∀c∈int, ∀x y∈float⟨f⟩, S[y.e] ≤ₙ x.e ⇒
    nearest⟨f,c * pow2 S[y.e],value x + value y⟩ ⇒ number⟨f,c * pow2 S[y.e] - value x⟩ =
  fun f c x y h near {
    let i = S[y.e]; let g = pow2 y.e; let vs = c * pow2 i; let vx = value x; let vy = value y;
    let mx = x.m; let d = difference i x.e {};
    let t = vx + vy; let l = c - mx * pow2 d; let a = abs l; let m = abs y.m;
    shift mx d i; sub_mul c (mx * pow2 d) (pow2 i);
    near x;
    abs_sub vx t; add_sub_left vx vy; triangle vs t vx; value_scale y; abs_scale l i;
    let v = m *ₙ g; leq_refl v; leq_add (abs (vs - t)) v v v {} {};
    show a *ₙ pow2 i ≤ₙ v +ₙ v using leq_trans (abs (vs - vx)) (abs (vs - t) +ₙ v) (v +ₙ v) {} {};
    mul_dist_l a g g; mul_dist_r a a g; mul_dist_r m m g;
    scale_leq (a +ₙ a) (m +ₙ m) y.e {}; leq_double a m {}; leq_trans a m f.b {} {};
    leq_trans i x.e f.emax {} {};
    { m = l, e = i }
  }

val difference_ordered : ∀f∈format, ∀x y s∈float⟨f⟩, y.e ≤ₙ x.e ⇒ rounding⟨f,value s,value x + value y⟩ ⇒
    number⟨f,value s - value x⟩ = fun f x y s h r {
  let b = f.b; let e = y.e; let vx = value x; let vy = value y; let mx = x.m; let my = y.m; let ms = s.m;
  let d = difference e x.e {}; let k = mx * pow2 d + my; let near = r.near;
  shift mx d e; mul_dist_right (mx * pow2 d) my (pow2 e);
  if abs k ≤ₙ b {
    let vs = value s; let t = vx + vy; show vs ≡ t using exact f vs t near { m = k, e = e };
    add_sub_left vx vy; y
  } else {
    greater (abs k) b {};
    let t = k * pow2 e; show vx + vy ≡ t; let r : rounding⟨f,value s,t⟩ = r;
    let c = coarse f k e s {} {} r; use c.exact; use c.result;
    let j = difference S[e] s.e {}; let l = ms * pow2 j; shift ms j S[e];
    if S[e] ≤ₙ x.e { larger_exponent f l x y {} near } else {
      let i = x.e; greater S[e] i {}; leq_anti i e {} {}; same_exponent f l x y {} {} near }
  }
}

//// Fast2Sum /////////////////////////////////////////////////////////////////

val opp_number : ∀f∈format, ∀x∈float⟨f⟩, ∃n, n∈(number⟨f,opp (value x)⟩ | n.e ≡ x.e) = fun f x {
  let m = x.m; mul_opp_left m (pow2 x.e); abs_opp m; { m = opp m, e = x.e } }

// A number that is not larger than another one can have the same exponent.
val smaller_exponent : ∀f∈format, ∀x y∈float⟨f⟩, abs (value y) ≤ₙ abs (value x) ⇒
    ∃n, n∈(number⟨f,value y⟩ | n.e ≤ₙ x.e) = fun f x y h {
  let i = x.e; let j = y.e; let m = y.m;
  if j ≤ₙ i { y } else {
    greater j i {}; leq_refl i; succ_leq i i {}; leq_trans i S[i] j {} {};
    let d = difference i j {}; let c = m * pow2 d; shift m d i;
    abs_scale c i; value_scale x; scale_leq (abs c) (abs x.m) i {}; leq_trans (abs c) (abs x.m) f.b {} {};
    { m = c, e = i }
  }
}

val fast_two_sum : ∀f∈format, ∀x y s∈float⟨f⟩, abs (value y) ≤ₙ abs (value x) ⇒
    rounding⟨f,value s,value x + value y⟩ ⇒ number⟨f,value s - value x⟩ = fun f x y s h r {
  difference_ordered f x (smaller_exponent f x y {}) s {} r }

//// 2Sum /////////////////////////////////////////////////////////////////////

val sub_zero_right : ∀m∈int, m - Zero ≡ m = fun m { add_zero_right m; qed }
val swap4 : ∀a c∈nat, (a +ₙ c) +ₙ (a +ₙ c) ≡ (a +ₙ a) +ₙ (c +ₙ c) = fun a c {
  add_assoc2 a c (a +ₙ c); add_assoc2 c a c; add_comm c a; add_assoc2 a c c; add_assoc2 a a (c +ₙ c); qed }
val two_mul : ∀g∈nat, 2 *ₙ g ≡ g +ₙ g = fun g { add_n_zero g; qed }
// If 2 * (b + r) ≤ 2 * b + 3, then r ≤ 1.
val mantissa_bound : ∀b r∈nat, (b +ₙ r) +ₙ (b +ₙ r) ≤ₙ 2 +ₙ (b +ₙ S[b]) ⇒ r ≤ₙ 1 = fun b r h {
  swap4 b r; let d = b +ₙ b; add_n_succ b b; add_n_succ d 2; add_n_succ d 1; add_n_succ d 0; add_n_zero d;
  let z = r +ₙ r; let y = b +ₙ r; show (d +ₙ z) ≤ₙ (d +ₙ 3); cancel_add d z 3 {};
  case r { Zero → qed | S[p] → case p { Zero → qed | S[q] → add_n_succ q S[q]; add_n_succ q q; let m = q +ₙ q; ✂ } } }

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

// The exponent of a number is at least [i], and its mantissa is large if it is not [i].
type normal⟨f:τ,i:τ,n:τ⟩ = ∃x, { x : x∈(number⟨f,n⟩ | i ≤ₙ x.e) ; cases : [ Smallest of x.e ≡ i ; Large of f.h ≤ₙ abs x.m ] }
val rec normalize : ∀f∈format, ∀i d∈nat, ∀m∈int, abs m ≤ₙ f.b ⇒ d +ₙ i ≤ₙ f.emax ⇒
    normal⟨f,i,m * pow2 (d +ₙ i)⟩ = fun f i d m hm hd {
  let b = f.b; let h = f.h; let a = abs m; leq_add_l d i;
  if h ≤ₙ a { { x = { m = m, e = d +ₙ i }, cases = Large } } else {
    case d {
      Zero → { x = { m = m, e = i }, cases = Smallest }
      S[p] →
        greater h a {}; leq_add S[a] S[a] h h {} {}; add_n_succ a a;
        let l = a +ₙ a; leq_refl l; succ_leq l l {}; leq_trans l S[l] b {} {};
        abs_add m m; leq_trans (abs (m + m)) l b {} {};
        let q = p +ₙ i; double_scale m q; leq_refl q; succ_leq q q {}; leq_trans q S[q] f.emax {} {};
        normalize f i p (m + m) {} {}
    }
  }
}

// If the exact sum is m * 2^e + r, where |r| ≤ 2^e, then the error is at most 2 * 2^e.
type candidate⟨f:τ,e:τ,m:τ⟩ = ∃c, { c : c∈int ; number : number⟨f,c * pow2 e⟩ ; dist : abs (c - m) ≤ₙ 1 }
val find_candidate : ∀f∈format, ∀e∈nat, ∀m t∈int, e ≤ₙ f.emax ⇒ abs m ≤ₙ f.b +ₙ f.b ⇒
    abs (m * pow2 e - t) ≤ₙ pow2 e ⇒ abs t +ₙ abs t ≤ₙ limit f ⇒ candidate⟨f,e,m⟩ = fun f e m t he hm hd ht {
  let b = f.b; let emax = f.emax; let g = pow2 e; let a = abs m;
  if S[e] ≤ₙ emax {
    let r = half m; let c = r.c; let n = abs c; use r.small; use r.dist;
    leq_trans (n +ₙ n) a (b +ₙ b) {} {}; leq_double n b {}; double_scale c e;
    { c = c + c, number = { m = c, e = S[e] }, dist = {} }
  } else {
    greater S[e] emax {}; leq_anti e emax {} {};
    if a ≤ₙ b { add_inv m; zero_leq 1; { c = m, number = { m = m, e = e }, dist = {} } } else {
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
      leq_refl b; { c = c, number = { m = c, e = e }, dist = {} }
    }
  }
}

// If the exponent [e] of [y] is the largest one, the error is at most 2 * 2^e.
val error_bound : ∀f∈format, ∀x y∈float⟨f⟩, ∀s∈int, x.e ≤ₙ y.e ⇒ rounding⟨f,s,value x + value y⟩ ⇒
    abs (s - (value x + value y)) ≤ₙ pow2 y.e +ₙ pow2 y.e = fun f x y s h r {
  let b = f.b; let i = x.e; let e = y.e; let g = pow2 e; let mx = x.m; let my = y.m;
  let vx = value x; let vy = value y; let t = vx + vy; let d = difference i e {};
  let q = divide d mx; let j = q.j; use q.small; use q.dist;
  let m = j + my; abs_add j my; leq_trans (abs j) (abs mx) b {} {};
  leq_add (abs j) (abs my) b b {} {}; leq_trans (abs m) (abs j +ₙ abs my) (b +ₙ b) {} {};
  // m * 2^e - t is j * 2^e - x
  mul_dist_right j my g; let z = j * g; add_opp_opp vx vy; sub_common z vx vy;
  shift j d i; sub_mul (j * pow2 d) mx (pow2 i); abs_scale (j * pow2 d - mx) i;
  leq_scale (abs (j * pow2 d - mx)) (pow2 d) i {}; pow2_add d i;
  show abs (m * g - t) ≤ₙ g;
  let l = find_candidate f e m t {} {} {} r.bound; let c = l.c; use l.dist;
  let near = r.near; near l.number;
  sub_mul c m g; abs_scale (c - m) e; leq_scale (abs (c - m)) 1 e {}; mul_one_n g;
  triangle (c * g) (m * g) t; leq_add (abs (c * g - m * g)) (abs (m * g - t)) g g {} {};
  leq_trans (abs (c * g - t)) (abs (c * g - m * g) +ₙ abs (m * g - t)) (g +ₙ g) {} {};
  leq_trans (abs (s - t)) (abs (c * g - t)) (g +ₙ g) {} {}
}

// The difference of two close numbers is exact (Sterbenz).
val close_difference : ∀f∈format, ∀x y∈float⟨f⟩, abs (value x - value y) ≤ₙ abs (value x) ⇒
    abs (value x - value y) ≤ₙ abs (value y) ⇒ number⟨f,value x - value y⟩ = fun f x y h1 h2 {
  let i = x.e; let j = y.e; let m = x.m; let n = y.m; value_scale x; value_scale y;
  if i ≤ₙ j {
    let d = difference i j {}; shift n d i; let c = m - n * pow2 d; sub_mul m (n * pow2 d) (pow2 i);
    abs_scale c i; scale_leq (abs c) (abs m) i {}; leq_trans (abs c) (abs m) f.b {} {};
    { m = c, e = i }
  } else {
    greater i j {}; leq_refl j; succ_leq j j {}; leq_trans j S[j] i {} {};
    let d = difference j i {}; shift m d j; let c = m * pow2 d - n; sub_mul (m * pow2 d) n (pow2 j);
    abs_scale c j; scale_leq (abs c) (abs n) j {}; leq_trans (abs c) (abs n) f.b {} {};
    { m = c, e = j }
  }
}

// For the results s of x + y and v of s - x, all the other operations are exact:
//   back = s - v,  left = x - back,  right = y - v,  and the error is left + right.
type exact_parts⟨f:τ,x:τ,y:τ,s:τ,v:τ⟩ = { back : number⟨f,s - v⟩ ; left : number⟨f,x - (s - v)⟩ ;
  right : number⟨f,y - v⟩ ; total : (x - (s - v)) + (y - v) ≡ (x + y) - s }

val total : ∀x y s v∈int, (x - (s - v)) + (y - v) ≡ (x + y) - s = fun x y s v {
  sub_associative2 x s v; let d = x - s; add_associative d v (y - v);
  show v + (y - v) ≡ y using {
    add_commutative y (opp v); add_associative v (opp v) y; add_inv v };
  add_associative x (opp s) y; add_commutative (opp s) y; add_associative x y (opp s); qed }

// The two first operations.
type two_steps⟨f:τ,x:τ,y:τ,s:τ,v:τ⟩ = { sum : rounding⟨f,s,x + y⟩ ; diff : rounding⟨f,v,s - x⟩ }

// The case where s - x is exact.
val easy_two_sum : ∀f∈format, ∀x y s v∈float⟨f⟩, two_steps⟨f,value x,value y,value s,value v⟩ ⇒
    number⟨f,value s - value x⟩ ⇒ exact_parts⟨f,value x,value y,value s,value v⟩ = fun f x y s v r n {
  let vx = value x; let vy = value y; let vs = value s; let vv = value v; let w = vs - vx;
  let diff = r.diff; let sum = r.sum; show vv ≡ w using exact f vv w diff.near n;
  add_sub vs vx; show vs - vv ≡ vx; add_inv vx; total vx vy vs vv; show vy - vv ≡ (vx + vy) - vs;
  { back = x, left = zero_number f, right = error_number f x y s sum.near, total = {} }
}

// If [y] has a large mantissa and is close to [w], it is also close to the result of the rounding of [w].
val close_result : ∀f∈format, ∀y v∈float⟨f⟩, ∀w∈int, f.h ≤ₙ abs y.m ⇒
    abs (value y - w) ≤ₙ pow2 y.e +ₙ pow2 y.e ⇒ nearest⟨f,value v,w⟩ ⇒ number⟨f,value y - value v⟩ =
  fun f y v w hh hw near {
    let h = f.h; let m = abs y.m; let g = pow2 y.e; let vy = value y; let vv = value v; let c = g +ₙ g;
    near y; abs_sub vv w; let a = abs (vy - vv); triangle vy w vv;
    leq_trans (abs (vv - w)) (abs (vy - w)) c {} {};
    leq_add (abs (vy - w)) (abs (w - vv)) c c {} {}; leq_trans a (abs (vy - w) +ₙ abs (w - vv)) (c +ₙ c) {} {};
    let u = abs vy; value_scale y; leq_trans 8 h m {} {}; leq_scale 8 m y.e {};
    eight g; leq_add a a (c +ₙ c) (c +ₙ c) {} {}; leq_trans (a +ₙ a) ((c +ₙ c) +ₙ (c +ₙ c)) u {} {};
    leq_add_l a a; leq_trans a (a +ₙ a) u {} {};
    let z = abs vv; triangle vy vv Zero; sub_zero_right vy; sub_zero_right vv;
    leq_trans (a +ₙ a) u (a +ₙ z) {} {}; cancel_add a a z {};
    close_difference f y v {} {}
  }

val hard_two_sum : ∀f∈format, ∀x y s v∈float⟨f⟩, f.h ≤ₙ abs y.m ⇒ x.e ≤ₙ y.e ⇒ x.e ≤ₙ s.e ⇒
    two_steps⟨f,value x,value y,value s,value v⟩ ⇒ exact_parts⟨f,value x,value y,value s,value v⟩ =
  fun f x y s v hh hy hs r {
    let vx = value x; let vy = value y; let vs = value s; let vv = value v; let w = vs - vx;
    let ox = opp_number f x; let sum = r.sum; let diff = r.diff;
    // the opposites of v - s and of the error of s - x
    opp_minus vv vs; let back : number⟨f,vs - vv⟩ = opp_number f (difference_ordered f s ox v {} diff);
    opp_minus w vv; left_error vx vs vv;
    let left : number⟨f,vx - (vs - vv)⟩ = opp_number f (error_number f s ox v diff.near);
    error_bound f x y vs {} sum; error_distance vx vy vs; abs_sub vy w;
    let right = close_result f y v w {} {} diff.near;
    total vx vy vs vv;
    { back = back, left = left, right = right, total = {} }
  }

val two_sum : ∀f∈format, ∀x y s v∈float⟨f⟩, two_steps⟨f,value x,value y,value s,value v⟩ ⇒
    exact_parts⟨f,value x,value y,value s,value v⟩ = fun f x y s v r {
  let b = f.b; let i = x.e; let j = y.e; let sum = r.sum;
  if j ≤ₙ i { easy_two_sum f x y s v r (difference_ordered f x y s {} sum) } else {
    greater j i {}; leq_refl i; succ_leq i i {}; leq_trans i S[i] j {} {};
    let d = difference i j {}; let n = normalize f i d y.m {} {}; let y = n.x;
    case n.cases {
      Smallest → leq_refl i; easy_two_sum f x y s v r (difference_ordered f x y s {} sum)
      Large →
        let vx = value x; let vy = value y; let vs = value s; let p = difference i y.e {}; let m = y.m;
        let k = x.m + m * pow2 p; shift m p i; mul_dist_right x.m (m * pow2 p) (pow2 i);
        if abs k ≤ₙ b {
          let t = vx + vy; show vs ≡ t using exact f vs t sum.near { m = k, e = i };
          add_sub_left vx vy; easy_two_sum f x y s v r y
        } else {
          greater (abs k) b {}; let t = k * pow2 i; show vx + vy ≡ t;
          let sum : rounding⟨f,value s,t⟩ = sum; let c = coarse f k i s {} {} sum; use c.result;
          leq_trans i S[i] s.e {} {};
          hard_two_sum f x y s v {} {} {} r
        }
    }
  }
}

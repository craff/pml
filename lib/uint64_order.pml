// Order of the machine integers, and indexes that are computed without overflow.
include lib.bool
include lib.comparison
include lib.nat
include lib.nat_proofs

// These names are hidden by the ones of the machine integers.
val nat_leq_trans : ∀a b c∈nat, a ≤ b ⇒ b ≤ c ⇒ a ≤ c = leq_trans
val nat_leq_anti : ∀a b∈nat, a ≤ b ⇒ b ≤ a ⇒ a ≡ b = leq_anti
val nat_add_assoc : ∀m n p∈nat, m + (n + p) ≡ (m + n) + p = add_assoc
val nat_add_comm : ∀m n∈nat, m + n ≡ n + m = add_comm
val nat_leq_add : ∀a1 b1 a2 b2∈nat, a1 ≤ a2 ⇒ b1 ≤ b2 ⇒ a1 + b1 ≤ a2 + b2 = leq_add

include lib.uint64
include lib.uint64_proofs

//// Comparison //////////////////////////////////////////////////////////////

val compare64 : uint64 ⇒ uint64 ⇒ cmp =
  fun x y { if x < y { Ls } else { if x =? y { Eq } else { Gr } } }

val nat_compare : ∀m n∈nat,
    (if m <ₙ n { Ls } else { if nat_eq m n { Eq } else { Gr } }) ≡ compare m n =
  fun m n { case compare m n { Ls → qed | Eq → qed | Gr → qed } }

val compare64_nat : ∀x y∈uint64, compare64 x y ≡ compare (to_nat x) (to_nat y) =
  fun x y {
    use lt_nat x y; use eq_nat x y; use nat_compare (to_nat x) (to_nat y);
    if x < y { qed } else { if x =? y { qed } else { qed } }
  }

val rec compare_trans : ∀x y z∈nat, agree (compare x z) (compose (compare x y) (compare y z)) =
  fun x y z {
    case (x, y, z) {
      (Zero, Zero, Zero) → qed
      (Zero, Zero, S[_]) → qed
      (Zero, S[y], Zero) → qed
      (Zero, S[y], S[z]) → case compare y z { Ls → qed | Eq → qed | Gr → qed }
      (S[x], Zero, Zero) → qed
      (S[x], Zero, S[z]) → case compare x z { Ls → qed | Eq → qed | Gr → qed }
      (S[x], S[y], Zero) → case compare x y { Ls → qed | Eq → qed | Gr → qed }
      (S[x], S[y], S[z]) → compare_trans x y z
    }
  }

val order64 : order⟨uint64⟩ =
  { f     = compare64
  , sym   = fun x y {
      use compare64_nat x y; use compare64_nat y x;
      use compare_sym (to_nat y) (to_nat x); qed }
  , refl  = fun x { use compare64_nat x x; use compare_refl (to_nat x); qed }
  , trans = fun x y z {
      use compare64_nat x y; use compare64_nat y z; use compare64_nat x z;
      use compare_trans (to_nat x) (to_nat y) (to_nat z); qed }
  , anti  = fun x y h {
      use compare64_nat x y; use compare_eq (to_nat x) (to_nat y) {};
      use to_nat_inj x y {}; qed } }

val nat_leq_le : ∀m n∈nat, (m ≤ₙ n) ≡ is_Le (compare m n) =
  fun m n { case compare m n { Ls → qed | Eq → qed | Gr → qed } }

val leq_le : ∀x y∈uint64, x ≤ y ⇒ is_Le (order64.f x y) =
  fun x y h {
    use leq_nat x y; use compare64_nat x y; use nat_leq_le (to_nat x) (to_nat y); qed
  }

val nat_leq_not_lt : ∀m n∈nat, m ≤ₙ n ⇒ ¬ m <ₙ n ⇒ compare m n ≡ Eq =
  fun m n h1 h2 { case compare m n { Ls → ✂ | Eq → qed | Gr → ✂ } }

val leq_trans64 : ∀x y z∈uint64, x ≤ y ⇒ y ≤ z ⇒ x ≤ z =
  fun x y z h1 h2 {
    use leq_nat x y; use leq_nat y z; use leq_nat x z;
    use nat_leq_trans (to_nat x) (to_nat y) (to_nat z) {} {}; qed
  }

val leq_refl64 : ∀x∈uint64, x ≤ x =
  fun x { use leq_nat x x; use leq_refl (to_nat x); qed }

val rec not_leq_succ : ∀m n∈nat, ¬ m ≤ₙ n ⇒ S[n] ≤ₙ m =
  fun m n h {
    case (m, n) {
      (Zero, Zero) → ✂
      (Zero, S[_]) → ✂
      (S[m], Zero) → use zero_leq m; qed
      (S[m], S[n]) → use not_leq_succ m n {}; qed
    }
  }

val not_leq : ∀x y∈uint64, ¬ x ≤ y ⇒ y ≤ x =
  fun x y h {
    use leq_nat x y; use leq_nat y x;
    use not_leq_succ (to_nat x) (to_nat y) {};
    let n = to_nat y;
    use leq_refl n; use succ_leq n n {}; use nat_leq_trans n S[n] (to_nat x) {} {}; qed
  }

val lt_pos : ∀x y∈uint64, x < y ⇒ 0u64 < y =
  fun x y h {
    use to_nat_zero; use lt_nat x y; use lt_nat 0u64 y;
    case to_nat y { Zero → case to_nat x { Zero → ✂ | S[_] → ✂ } | S[_] → qed }
  }

// There is nothing between an integer and the next one.
val next_leq : ∀x y∈uint64, x < x + 1u64 ⇒ ¬ y ≤ x ⇒ x + 1u64 ≤ y =
  fun x y h1 h2 {
    use lt_pos x (x + 1u64) {}; use to_nat_succ (x + 1u64) {}; use add_sub x 1u64;
    use leq_nat y x; use leq_nat (x + 1u64) y;
    use not_leq_succ (to_nat y) (to_nat x) {}; qed
  }

val leq_not_lt : ∀x y∈uint64, x ≤ y ⇒ ¬ x < y ⇒ x ≡ y =
  fun x y h1 h2 {
    use leq_nat x y; use lt_nat x y; use compare64_nat x y;
    use nat_leq_not_lt (to_nat x) (to_nat y) {} {};
    use compare_eq (to_nat x) (to_nat y) {}; use to_nat_inj x y {}; qed
  }

//// Middle of an interval ///////////////////////////////////////////////////

val rec add_minus_same : ∀a n∈nat, (a +ₙ n) -ₙ n ≡ a =
  fun a n {
    use add_n_zero a;
    case (n, a) {
      (Zero, Zero) → qed
      (Zero, S[_]) → qed
      (S[n], _)    → use add_n_succ a n; use add_minus_same a n; qed
    }
  }

val rec leq_add_l : ∀a n∈nat, n ≤ₙ a +ₙ n =
  fun a n {
    case n {
      Zero → use zero_leq (a +ₙ 0); qed
      S[n] → use add_n_succ a n; use leq_add_l a n; qed
    }
  }

val rec lt_add : ∀a m n∈nat, m <ₙ n ⇒ a +ₙ m <ₙ a +ₙ n =
  fun a m n h {
    case a { Zero → qed | S[a] → use lt_add a m n {}; qed }
  }

val add_no_carry : ∀x y z∈uint64, y ≤ z ⇒ x ≤ x + z ⇒ to_nat (x + y) ≡ to_nat x +ₙ to_nat y =
  fun x y z h1 h2 {
    let d = z - y;
    use sub_add z y; use add_comm y d;
    use add_nat y d {}; use add_nat x z {};
    use nat_add_assoc (to_nat x) (to_nat y) (to_nat d);
    use leq_add_l (to_nat x +ₙ to_nat y) (to_nat d);
    use leq_nat d (x + z);
    use add_assoc x y d; use add_sub (x + y) d;
    use sub_nat (x + z) d {};
    use add_minus_same (to_nat x +ₙ to_nat y) (to_nat d);
    qed
  }

// The middle of an interval.
val middle : ∀lo hi∈uint64, lo < hi ⇒ 1u64 < hi - lo ⇒
    (lo < lo + (hi - lo) / 2u64 && lo + (hi - lo) / 2u64 < hi) =
  fun lo hi h1 h2 {
    let n = hi - lo; let m = n / 2u64;
    use half n {}; use lt_leq m n {}; use lt_leq lo hi {};
    use sub_add hi lo; use add_comm lo n;
    use add_no_carry lo m n {} {}; use add_nat lo n {};
    use to_nat_zero; use lt_nat 0u64 m; use lt_nat m n;
    use lt_add (to_nat lo) 0 (to_nat m) {}; use add_n_zero (to_nat lo);
    use lt_add (to_nat lo) (to_nat m) (to_nat n) {};
    use lt_nat lo (lo + m); use lt_nat (lo + m) hi;
    qed
  }

// Both parts are smaller.
val middle_size : ∀lo hi∈uint64, lo < hi ⇒ 1u64 < hi - lo ⇒
    ((lo + (hi - lo) / 2u64) - lo < hi - lo && hi - (lo + (hi - lo) / 2u64) < hi - lo) =
  fun lo hi h1 h2 {
    let n = hi - lo; let m = n / 2u64;
    use half n {}; use lt_leq m n {};
    use sub_add hi lo; use add_comm lo n;
    use add_comm lo m; use add_sub m lo;
    use add_sub_assoc lo m n; use add_comm (lo + m) (n - m); use add_sub (n - m) (lo + m);
    use sub_lt n m {} {};
    qed
  }

//// Next index //////////////////////////////////////////////////////////////

val lt_not_leq : ∀m n∈nat, m <ₙ n ⇒ ¬ n ≤ₙ m =
  fun m n h {
    use compare_sym m n;
    case compare m n { Ls → case compare n m { Ls → ✂ | Eq → ✂ | Gr → qed }
                     | Eq → ✂ | Gr → ✂ } }

val lt_not_leq64 : ∀x y∈uint64, x < y ⇒ ¬ y ≤ x =
  fun x y h {
    use lt_nat x y; use leq_nat y x; use lt_not_leq (to_nat x) (to_nat y) {}; qed }

val leq_anti64 : ∀x y∈uint64, x ≤ y ⇒ y ≤ x ⇒ x ≡ y =
  fun x y h1 h2 {
    use leq_nat x y; use leq_nat y x;
    use nat_leq_anti (to_nat x) (to_nat y) {} {}; use to_nat_inj x y {}; qed
  }

val pos_leq_one : ∀x∈uint64, 0u64 < x ⇒ 1u64 ≤ x =
  fun x h {
    use to_nat_zero; use to_nat_one; use lt_nat 0u64 x; use leq_nat 1u64 x;
    case to_nat x { Zero → ✂ | S[p] → use zero_leq p; qed }
  }

val next_index : ∀i hi∈uint64, i < hi ⇒
    ((i < i + 1u64 && i + 1u64 ≤ hi) && hi - (i + 1u64) < hi - i) =
  fun i hi h {
    let n = hi - i;
    use sub_pos hi i {}; use pos_leq_one n {}; use lt_leq i hi {};
    use sub_add hi i; use add_comm i n;
    use add_no_carry i 1u64 n {} {}; use add_nat i n {};
    use to_nat_zero; use to_nat_one;
    use lt_add (to_nat i) 0 1 {}; use add_n_zero (to_nat i);
    use lt_nat i (i + 1u64);
    use add_sub_assoc i 1u64 n; use add_comm (i + 1u64) (n - 1u64);
    use add_sub (n - 1u64) (i + 1u64); use sub_lt n 1u64 {} {};
    use lt_not_leq64 i hi {}; use next_leq i hi {} {}; qed
  }

// A distance that is smaller than the one between two integers.
val shift_leq : ∀x y d∈uint64, x ≤ y ⇒ d ≤ y - x ⇒ (x ≤ x + d && x + d ≤ y) =
  fun x y d h1 h2 {
    let n = y - x;
    use sub_add y x; use add_comm x n;
    use add_no_carry x d n {} {}; use add_nat x n {};
    use leq_add_l (to_nat d) (to_nat x); use nat_add_comm (to_nat d) (to_nat x);
    use leq_nat x (x + d); use leq_nat (x + d) y; use leq_nat d n;
    use leq_refl (to_nat x); use nat_leq_add (to_nat x) (to_nat d) (to_nat x) (to_nat n) {} {};
    qed
  }

//// Remainder of small numbers //////////////////////////////////////////////

val nat_leq_lt_trans : ∀m n p∈nat, m ≤ₙ n ⇒ n <ₙ p ⇒ m <ₙ p =
  fun m n p h1 h2 {
    use compare_trans m n p;
    case compare n p {
      Ls → case compare m n { Ls → case compare m p { Ls → qed | Eq → ✂ | Gr → ✂ }
                            | Eq → case compare m p { Ls → qed | Eq → ✂ | Gr → ✂ }
                            | Gr → ✂ }
      Eq → ✂ | Gr → ✂ }
  }
val nat_lt_leq_trans : ∀m n p∈nat, m <ₙ n ⇒ n ≤ₙ p ⇒ m <ₙ p =
  fun m n p h1 h2 {
    use compare_trans m n p;
    case compare m n {
      Ls → case compare n p { Ls → case compare m p { Ls → qed | Eq → ✂ | Gr → ✂ }
                            | Eq → case compare m p { Ls → qed | Eq → ✂ | Gr → ✂ }
                            | Gr → ✂ }
      Eq → ✂ | Gr → ✂ }
  }
val leq_lt_trans64 : ∀x y z∈uint64, x ≤ y ⇒ y < z ⇒ x < z =
  fun x y z h1 h2 {
    use leq_nat x y; use lt_nat y z; use lt_nat x z;
    use nat_leq_lt_trans (to_nat x) (to_nat y) (to_nat z) {} {}; qed
  }
val lt_leq_trans64 : ∀x y z∈uint64, x < y ⇒ y ≤ z ⇒ x < z =
  fun x y z h1 h2 {
    use lt_nat x y; use leq_nat y z; use lt_nat x z;
    use nat_lt_leq_trans (to_nat x) (to_nat y) (to_nat z) {} {}; qed
  }

val leq_add3 : ∀m p r∈nat, m ≤ₙ (m +ₙ p) +ₙ r =
  fun m p r {
    use nat_add_assoc m p r; let n = p +ₙ r;
    use nat_add_comm m n; use leq_add_l n m; qed }
val succ_mul : ∀q m∈nat, S[q] *ₙ m ≡ m +ₙ q *ₙ m = fun q m { qed }
val lt_leq_absurd : ∀a, ∀m n∈nat, m <ₙ n ⇒ n ≤ₙ m ⇒ a =
  fun m n h1 h2 { use lt_not_leq m n {}; ✂ }

val nat_mod_small : ∀q m r∈nat, q *ₙ m +ₙ r <ₙ m ⇒ r ≡ q *ₙ m +ₙ r =
  fun q m r h {
    case q {
      Zero → qed
      S[q] → let p = q *ₙ m;
             use succ_mul q m; use leq_add3 m p r;
             lt_leq_absurd (S[q] *ₙ m +ₙ r) m {} {}
    }
  }
val mod_small : ∀x∈uint64, ∀y∈pos64, x < y ⇒ x % y ≡ x =
  fun x y h {
    use div_mod_nat x y; use lt_nat x y;
    use nat_mod_small (to_nat (x / y)) (to_nat y) (to_nat (x % y)) {};
    use to_nat_inj (x % y) x {}; qed
  }

val nat_not_leq_lt : ∀m n∈nat, ¬ n ≤ₙ m ⇒ m <ₙ n =
  fun m n h {
    use compare_sym m n;
    case compare m n { Ls → qed
      | Eq → ✂
      | Gr → case compare n m { Ls → ✂ | Eq → ✂ | Gr → ✂ } }
  }
val not_leq_lt : ∀x y∈uint64, ¬ y ≤ x ⇒ x < y =
  fun x y h { use leq_nat y x; use lt_nat x y; use nat_not_leq_lt (to_nat x) (to_nat y) {}; qed }

// The converse of [shift_leq]: a distance from [p] to an integer before [p + n].
val distance_leq : ∀p n i∈uint64, p ≤ i ⇒ i ≤ p + n ⇒ i - p ≤ n =
  fun p n i h1 h2 {
    let d = i - p;
    if d ≤ n { qed } else {
      use not_leq_lt n d {}; use not_leq d n {};
      use sub_add i p; use add_comm p d;
      use add_no_carry p d d (leq_refl64 d) {}; use add_no_carry p n d {} {};
      use lt_nat n d; use lt_add (to_nat p) (to_nat n) (to_nat d) {};
      show to_nat (p + d) ≡ to_nat i;
      use lt_nat (p + n) i; use leq_nat i (p + n);
      lt_leq_absurd (to_nat (p + n)) (to_nat i) {} {}
    }
  }

// What remains of [n] elements from [p], before [l], after the first [m] ones.
val rest_leq : ∀p n m l∈uint64, p ≤ l ⇒ n ≤ l - p ⇒ m ≤ n ⇒ (p + m ≤ l && n - m ≤ l - (p + m)) =
  fun p n m l h1 h2 h3 {
    use leq_trans64 m n (l - p) {} {}; use shift_leq p l m {} {};
    let q = l - (p + m);
    use sub_add l (p + m); use add_comm p m; use add_assoc q m p; use add_sub (q + m) p; use add_comm q m;
    show n ≤ m + q; use distance_leq m q n {} {}; qed
  }

val sub_zero64 : ∀x∈uint64, x - 0u64 ≡ x = fun x { use add_zero x; use add_sub x 0u64; qed }
val sub_self : ∀x∈uint64, x - x ≡ 0u64 =
  fun x { use add_zero x; use add_comm x 0u64; use add_sub 0u64 x; qed }

//// Predecessor /////////////////////////////////////////////////////////////

val dec64 : ∀n∈uint64, ¬ n =? 0u64 ⇒ to_nat n ≡ S[to_nat (n - 1u64)] =
  fun n h {
    use to_nat_zero; use lt_nat 0u64 n;
    use eq_nat n 0u64;
    case to_nat n { Zero → ✂ | S[_] → use to_nat_succ n {}; qed }
  }

val leq_pred_self : ∀d∈uint64, ¬ d =? 0u64 ⇒ d - 1u64 ≤ d = fun d h {
  let e = d - 1u64; use dec64 d {}; use leq_nat e d; let n = to_nat e; use leq_refl n; use succ_leq n n {}; qed }
// The numbers up to [d - 1] are the ones before [d].
val rec succ_leq_not : ∀m n∈nat, S[n] ≤ₙ m ≡ not (m ≤ₙ n) = fun m n {
  case m {
    0    → use zero_leq n; qed
    S[m] → case n { 0 → use zero_leq m; case m { 0 → qed | S[_] → qed } | S[n] → use succ_leq_not m n; qed } } }
val before_leq : ∀c d∈uint64, ¬ d =? 0u64 ⇒ c ≤ d - 1u64 ≡ not (d ≤ c) = fun c d h {
  let e = d - 1u64; use dec64 d {}; use leq_nat c e; use leq_nat d c; let n = to_nat e; let m = to_nat c;
  use succ_leq_not m n; case m ≤ₙ n { true → qed | false → qed } }

//// From a natural number ///////////////////////////////////////////////////

val rec nat_eq_same : ∀m n∈nat, nat_eq m n ⇒ m ≡ n = fun m n h {
  case (m, n) {
    (Zero, Zero) → qed
    (Zero, S[_]) → ✂
    (S[p], Zero) → ✂
    (S[p], S[q]) → use nat_eq_same p q {}; qed
  } }
val rec nat_leq_pred : ∀n l∈nat, n ≤ₙ S[l] ⇒ ¬ nat_eq n S[l] ⇒ n ≤ₙ l = fun n l h e {
  case (n, l) {
    (Zero, Zero)    → qed
    (Zero, S[_])    → qed
    (S[Zero], Zero) → ✂
    (S[S[_]], Zero) → ✂
    (S[p], S[q])    → use nat_leq_pred p q {} {}; qed
  } }

// The machine integer which has this value.
type machine⟨n⟩ = ∃x, x∈(uint64 | to_nat x ≡ n)

val rec machine_below : ∀k∈nat, ∀u∈uint64, to_nat u ≡ k ⇒ ∀n∈nat, n ≤ₙ k ⇒ machine⟨n⟩ =
  fun k u e n h {
    if nat_eq n k { nat_eq_same n k {}; u } else {
      case (k, n) {
        (Zero, Zero) → ✂
        (Zero, S[_]) → ✂
        (S[l], _)    → use to_nat_zero; use eq_nat u 0u64;
                       if u =? 0u64 { ✂ } else {
                         use dec64 u {}; use nat_leq_pred n l {} {};
                         machine_below l (u - 1u64) {} n {}
                       }
      }
    }
  }
val machine_nat : ∀u∈uint64, ∀n∈nat, n ≤ₙ to_nat u ⇒ machine⟨n⟩ =
  fun u n h { machine_below (to_nat u) u {} n {} }

//// Equality ////////////////////////////////////////////////////////////////

val eq_refl64 : ∀x∈uint64, x =? x = fun x {
  use eq_nat x x; use compare_refl (to_nat x); qed }
val nat_eq_compare : ∀m n∈nat, nat_eq m n ⇒ compare m n ≡ Eq =
  fun m n h { case compare m n { Ls → ✂ | Eq → qed | Gr → ✂ } }
val eq_equal : ∀x y∈uint64, x =? y ⇒ x ≡ y = fun x y h {
  use eq_nat x y; use nat_eq_compare (to_nat x) (to_nat y) {};
  use compare_eq (to_nat x) (to_nat y) {}; use to_nat_inj x y {}; qed }

// 0 is the smallest one.
val zero_leq64 : ∀x∈uint64, 0u64 ≤ x =
  fun x { use to_nat_zero; use leq_nat 0u64 x; use zero_leq (to_nat x); qed }

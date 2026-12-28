// Searches in arrays.
include lib.bool
include lib.comparison
include lib.nat
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.array

val inside_between : ∀a, ∀t∈array⟨a⟩, ∀lo hi∈index⟨t⟩, ∀i∈uint64,
    lo ≤ i ⇒ i ≤ hi ⇒ inside t i =
  fun t lo hi i h1 h2 {
    use inside_law t lo; use inside_law t hi; use inside_law t i;
    let a = array_min t; let b = array_max t;
    if a ≤ lo { if hi ≤ b { use leq_trans64 a lo i {} {}; use leq_trans64 i hi b {} {}; qed }
                else { if a ≤ hi { ✂ } else { ✂ } } } else { ✂ }
  }

//// Search by dichotomy, for any order //////////////////////////////////////

type sorted⟨o,t⟩ = ∀i j∈index⟨t⟩, i ≤ j ⇒ is_Le (o.f (array_get t i) (array_get t j))

type search_result⟨o,t,x⟩ =
  [ Found  of ∃i, i∈((uint64 | inside t i) | o.f (array_get t i) x ≡ Eq)
  ; Absent of ∀i∈index⟨t⟩, is_Eq (o.f (array_get t i) x) ≡ false ]

val leq_less : ∀a, ∀o∈order⟨a⟩, ∀x y z∈a, is_Le (o.f x y) ⇒ o.f y z ≡ Ls ⇒ o.f x z ≡ Ls =
  fun o x y z h1 h2 {
    use o.trans x y z;
    case o.f x y { Ls → case o.f x z { Ls → qed | Eq → ✂ | Gr → ✂ }
                 | Eq → case o.f x z { Ls → qed | Eq → ✂ | Gr → ✂ }
                 | Gr → ✂ }
  }
val greater_leq : ∀a, ∀o∈order⟨a⟩, ∀x y z∈a, is_Le (o.f x y) ⇒ o.f x z ≡ Gr ⇒ o.f y z ≡ Gr =
  fun o x y z h1 h2 {
    use o.trans y x z; use o.sym x y;
    case o.f x y { Ls → case o.f y z { Ls → ✂ | Eq → ✂ | Gr → qed }
                 | Eq → case o.f y z { Ls → ✂ | Eq → ✂ | Gr → qed }
                 | Gr → ✂ }
  }

// The value [x] is strictly between the ones of the indexes [lo] and [hi], and the unary
// [k] is the size of the interval.
val rec search_from : ∀a, ∀o∈order⟨a⟩, ∀t∈array⟨a⟩, sorted⟨o,t⟩ ⇒ ∀x∈a,
    ∀s, ∀k∈nat^s, ∀lo hi∈index⟨t⟩, k ≡ to_nat (hi - lo) ⇒ lo < hi ⇒
    o.f (array_get t lo) x ≡ Ls ⇒ o.f (array_get t hi) x ≡ Gr ⇒ search_result⟨o,t,x⟩ =
  fun o t h x k lo hi hk hlt h1 h2 {
    let n = hi - lo;
    if 1u64 < n {
      let m = lo + n / 2u64;
      use middle lo hi {} {}; use middle_size lo hi {} {};
      use lt_leq lo m {}; use lt_leq m hi {};
      use inside_between t lo hi m {} {};
      use lt_nat (m - lo) n; use lt_nat (hi - m) n;
      case k {
        Zero → use sub_pos hi lo {}; use lt_nat 0u64 n; use to_nat_zero; ✂
        S[q] →
          case o.f (array_get t m) x {
            Eq → Found[m]
            Gr → let k = size S[q] (m - lo) {}; search_from o t h x k lo m {} {} {} {}
            Ls → let k = size S[q] (hi - m) {}; search_from o t h x k m hi {} {} {} {}
          }
      }
    } else {
      use sub_pos hi lo {}; use is_one n {} {}; use sub_add hi lo; use add_comm lo n;
      Absent[fun i {
        if i ≤ lo {
          use leq_less o (array_get t i) (array_get t lo) x (h i lo {}) {}; qed
        } else {
          use next_leq lo i {} {};
          use greater_leq o (array_get t hi) (array_get t i) x (h hi i {}) {}; qed
        } }]
    }
  }

val search : ∀a, ∀o∈order⟨a⟩, ∀t∈array⟨a⟩, sorted⟨o,t⟩ ⇒ ∀x∈a, search_result⟨o,t,x⟩ =
  fun o t h x {
    let lo = array_min t; let hi = array_max t;
    use inside_law t lo; use inside_law t hi; use leq_refl64 lo; use leq_refl64 hi;
    if lo ≤ hi {
      case o.f (array_get t lo) x {
        Eq → Found[lo]
        Gr → Absent[fun i {
               use inside_law t i;
               use greater_leq o (array_get t lo) (array_get t i) x (h lo i {}) {}; qed }]
        Ls →
          case o.f (array_get t hi) x {
            Eq → Found[hi]
            Ls → Absent[fun i {
                   use inside_law t i;
                   use leq_less o (array_get t i) (array_get t hi) x (h i hi {}) {}; qed }]
            Gr → if lo < hi { search_from o t h x (to_nat (hi - lo)) lo hi {} {} {} {} }
                 else { use leq_not_lt lo hi {} {}; ✂ }
          }
      }
    } else {
      Absent[fun i {
        use inside_law t i;
        if lo ≤ i { if i ≤ hi { use leq_trans64 lo i hi {} {}; ✂ } else { ✂ } } else { ✂ } }]
    }
  }

//// Maximum /////////////////////////////////////////////////////////////////

type maximum_index⟨o,t⟩ = ∃i,
  { i    : i∈index⟨t⟩
  ; best : ∀j∈index⟨t⟩, is_Le (o.f (array_get t j) (array_get t i)) }

val le_trans : ∀a, ∀o∈order⟨a⟩, ∀x y z∈a, is_Le (o.f x y) ⇒ is_Le (o.f y z) ⇒ is_Le (o.f x z) =
  fun o x y z h1 h2 {
    use o.trans x y z;
    case o.f x y {
      Ls → case o.f y z { Ls → case o.f x z { Ls → qed | Eq → ✂ | Gr → ✂ }
                        | Eq → case o.f x z { Ls → qed | Eq → ✂ | Gr → ✂ } | Gr → ✂ }
      Eq → case o.f y z { Ls → case o.f x z { Ls → qed | Eq → ✂ | Gr → ✂ }
                        | Eq → case o.f x z { Ls → ✂ | Eq → qed | Gr → ✂ } | Gr → ✂ }
      Gr → ✂
    }
  }

// The index [m] is the best one until [i], and the unary [k] is the number of others.
val rec maximum_from : ∀a, ∀o∈order⟨a⟩, ∀t∈array⟨a⟩, ∀s, ∀k∈nat^s, ∀m i∈index⟨t⟩,
    k ≡ to_nat (array_max t - i) ⇒
    (∀j∈index⟨t⟩, j ≤ i ⇒ is_Le (o.f (array_get t j) (array_get t m))) ⇒ maximum_index⟨o,t⟩ =
  fun o t k m i hk h {
    let hi = array_max t; let n = hi - i;
    use inside_law t i;
    if i < hi {
      let i' = i + 1u64;
      use next_index i hi {}; use lt_leq i i' {};
      use inside_law t i'; use leq_trans64 (array_min t) i i' {} {};
      let x = array_get t i'; let y = array_get t m;
      use lt_nat (hi - i') n;
      case k {
        Zero → use sub_pos hi i {}; use lt_nat 0u64 n; use to_nat_zero; ✂
        S[q] →
          let k = size S[q] (hi - i') {};
          if is_Le (o.f x y) {
            maximum_from o t k m i' {} (fun j hj {
              if j ≤ i { h j {} } else {
                use next_leq i j {} {}; use leq_anti64 j i' {} {}; qed } })
          } else {
            maximum_from o t k i' i' {} (fun j hj {
              use o.sym x y;
              if j ≤ i {
                use h j {};
                case o.f x y { Ls → ✂ | Eq → ✂
                  | Gr → use le_trans o (array_get t j) y x {} {}; qed }
              } else {
                use next_leq i j {} {}; use leq_anti64 j i' {} {}; use o.refl x; qed } })
          }
      }
    } else {
      use leq_not_lt i hi {} {};
      { i = m, best = fun j { use inside_law t j; h j {} } }
    }
  }

val maximum : ∀a, ∀o∈order⟨a⟩, ∀t∈array⟨a⟩, array_min t ≤ array_max t ⇒ maximum_index⟨o,t⟩ =
  fun o t h {
    let lo = array_min t;
    use inside_law t lo; use leq_refl64 lo;
    maximum_from o t (to_nat (array_max t - lo)) lo lo {} (fun j hj {
      use inside_law t j;
      if lo ≤ j { use leq_anti64 j lo {} {}; use o.refl (array_get t lo); qed } else { ✂ } })
  }

// Searches in arrays, for all the types of indexes and all the orders on the elements.
include lib.bool
include lib.comparison
include lib.nat
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.array
include lib.index

//// Search by dichotomy /////////////////////////////////////////////////////

type sorted⟨i,ix,o,t⟩ =
  ∀k l∈index⟨i,t⟩, ix.leq k l ⇒ is_Le (o.f (array_get t k) (array_get t l))

type search_result⟨i,o,t,x⟩ =
  [ Found  of ∃k, k∈((i | inside t k) | o.f (array_get t k) x ≡ Eq)
  ; Absent of ∀k∈index⟨i,t⟩, ¬ is_Eq (o.f (array_get t k) x) ]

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

// The value [x] is strictly between the ones of the indexes [lo] and [hi], and [k] is the
// size of the interval.
val rec search_from : ∀i a, ∀ix∈indexes⟨i⟩, ∀o∈order⟨a⟩, ∀t∈array⟨i,a⟩,
    sorted⟨i,ix,o,t⟩ ⇒ ∀x∈a, ∀s, ∀k∈sized64⟨s⟩, ∀lo hi∈index⟨i,t⟩,
    k.int ≡ ix.dist lo hi ⇒ ix.leq lo hi ⇒ 0u64 < ix.dist lo hi ⇒
    o.f (array_get t lo) x ≡ Ls ⇒ o.f (array_get t hi) x ≡ Gr ⇒ search_result⟨i,o,t,x⟩ =
  fun ix o t h x k lo hi hk hl pos h1 h2 {
    let n = k.int;
    if 1u64 < n {
      let m = ix.shift lo (n / 2u64);
      use index_middle ix lo hi {} {}; use index_middle_pos ix lo hi {} {}; use index_between ix t lo hi m {} {};
      let n1 = ix.dist lo m; let n2 = ix.dist m hi; use lt_nat n1 n; use lt_nat n2 n;
      let #erased u = k.nat; use k.same;
      case #erased u {
        Zero → use lt_nat 0u64 n; use to_nat_zero; ✂
        S[q] →
          case o.f (array_get t m) x {
            Eq → Found[m]
            Gr → let k = smaller64⟨S[q],n1⟩; search_from ix o t h x k lo m {} {} {} {} {}
            Ls → let k = smaller64⟨S[q],n2⟩; search_from ix o t h x k m hi {} {} {} {} {}
          }
      }
    } else {
      use is_one n {} {}; use index_one ix lo hi {} {};
      Absent[fun k {
        if ix.leq k lo {
          use leq_less o (array_get t k) (array_get t lo) x (h k lo {}) {}; qed
        } else {
          use index_next_leq ix lo k {};
          use greater_leq o (array_get t hi) (array_get t k) x (h hi k {}) {}; qed
        } }]
    }
  }

val search : ∀i a, ∀ix∈indexes⟨i⟩, ∀o∈order⟨a⟩, ∀t∈array⟨i,a⟩,
    sorted⟨i,ix,o,t⟩ ⇒ ∀x∈a, search_result⟨i,o,t,x⟩ =
  fun ix o t h x {
    let lo = array_min t; let hi = array_max t;
    use ix.bounds t lo; use ix.bounds t hi; use index_refl ix lo; use index_refl ix hi;
    if ix.leq lo hi {
      case o.f (array_get t lo) x {
        Eq → Found[lo]
        Gr → Absent[fun k {
               use ix.bounds t k;
               use greater_leq o (array_get t lo) (array_get t k) x (h lo k {}) {}; qed }]
        Ls →
          case o.f (array_get t hi) x {
            Eq → Found[hi]
            Ls → Absent[fun k {
                   use ix.bounds t k;
                   use leq_less o (array_get t k) (array_get t hi) x (h k hi {}) {}; qed }]
            Gr → if ix.leq hi lo { use index_anti ix lo hi {} {}; ✂ } else {
                   use index_pos ix lo hi {};
                   let d = ix.dist lo hi; let k = sized d; search_from ix o t h x k lo hi {} {} {} {} {} }
          }
      }
    } else {
      Absent[fun k {
        use ix.bounds t k;
        if ix.leq lo k { if ix.leq k hi { use index_trans ix lo k hi {} {}; ✂ } else { ✂ } }
        else { ✂ } }]
    }
  }

//// Maximum /////////////////////////////////////////////////////////////////

type maximum_index⟨i,o,t⟩ = ∃k,
  { k    : k∈index⟨i,t⟩
  ; best : ∀l∈index⟨i,t⟩, is_Le (o.f (array_get t l) (array_get t k)) }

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

// The index [m] is the best one until [k], and [n] is the number of others.
val rec maximum_from : ∀i a, ∀ix∈indexes⟨i⟩, ∀o∈order⟨a⟩, ∀t∈array⟨i,a⟩, ∀s, ∀n∈sized64⟨s⟩,
    ∀m k∈index⟨i,t⟩, n.int ≡ ix.dist k (array_max t) ⇒
    (∀l∈index⟨i,t⟩, ix.leq l k ⇒ is_Le (o.f (array_get t l) (array_get t m))) ⇒
    maximum_index⟨i,o,t⟩ =
  fun ix o t n m k hn h {
    let hi = array_max t;
    use ix.bounds t k;
    if ix.leq hi k {
      { k = m, best = fun l { use ix.bounds t l; use index_trans ix l hi k {} {}; h l {} } }
    } else {
      let k' = ix.shift k 1u64;
      use index_next ix k hi {};
      use index_trans ix (array_min t) k k' {} {}; use ix.bounds t k';
      let x = array_get t k'; let y = array_get t m;
      let d = ix.dist k hi; let d' = ix.dist k' hi;
      use lt_nat d' d;
      let #erased u = n.nat; use n.same;
      case #erased u {
        Zero → use index_pos ix k hi {}; use lt_nat 0u64 d; use to_nat_zero; ✂
        S[q] →
          let n = smaller64⟨S[q],d'⟩;
          if is_Le (o.f x y) {
            maximum_from ix o t n m k' {} (fun l hl {
              if ix.leq l k { h l {} } else {
                use index_next_leq ix k l {}; use index_anti ix l k' {} {}; qed } })
          } else {
            maximum_from ix o t n k' k' {} (fun l hl {
              use o.sym x y;
              if ix.leq l k {
                use h l {};
                case o.f x y { Ls → ✂ | Eq → ✂
                  | Gr → use le_trans o (array_get t l) y x {} {}; qed }
              } else {
                use index_next_leq ix k l {}; use index_anti ix l k' {} {}; use o.refl x; qed } })
          }
      }
    }
  }

val maximum : ∀i a, ∀ix∈indexes⟨i⟩, ∀o∈order⟨a⟩, ∀t∈array⟨i,a⟩,
    ix.leq (array_min t) (array_max t) ⇒ maximum_index⟨i,o,t⟩ =
  fun ix o t h {
    let lo = array_min t;
    use ix.bounds t lo; use index_refl ix lo;
    let d = ix.dist lo (array_max t); let n = sized d;
    maximum_from ix o t n lo lo {} (fun l hl {
      use ix.bounds t l;
      if ix.leq lo l { use index_anti ix l lo {} {}; use o.refl (array_get t lo); qed }
      else { ✂ } })
  }

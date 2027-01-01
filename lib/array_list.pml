// The elements of a region of an array as a list, for all the types of indexes: the algorithms on arrays have the laws of
// the ones on lists.
include lib.bool
include lib.list
include lib.nat
include lib.uint64
include lib.uint64_order
include lib.uint64_rec
include lib.array
include lib.index
include lib.array_blit
include lib.array_fill

// The [k + 1] elements from the index [p].
val rec listed : ∀i a, ∀ix∈indexes⟨i⟩, ∀t∈array⟨i,a⟩, ∀o, ∀k∈sized64⟨o⟩, ∀p∈i, fits⟨ix,t,p,k.int⟩ ⇒ list⟨a⟩ =
  fun ix t k p h {
    let d = k.int; use fits_first ix t p d {};
    case k {
      0u64     → array_get t p :: []
      l + 1u64 → use fits_next ix t p d {} {}; let e = d - 1u64; show l.int ≡ e;
                 array_get t p :: listed ix t l (ix.shift p 1u64) {} } }

// It is not empty.
val listed_first : ∀i a, ∀ix∈indexes⟨i⟩, ∀t∈array⟨i,a⟩, ∀o, ∀k∈sized64⟨o⟩, ∀p∈i, fits⟨ix,t,p,k.int⟩ ⇒
    ∃l, l∈(list⟨a⟩ | listed ix t k p {} ≡ array_get t p :: l) = fun ix t k p h {
  let d = k.int; use fits_first ix t p d {};
  case k {
    0u64     → []
    l + 1u64 → use fits_next ix t p d {} {}; let e = d - 1u64; show l.int ≡ e; listed ix t l (ix.shift p 1u64) {} } }
// The list only depends on the number of elements.
val rec listed_same : ∀i a, ∀ix∈indexes⟨i⟩, ∀t∈array⟨i,a⟩, ∀o1, ∀k∈sized64⟨o1⟩, ∀o2, ∀l∈sized64⟨o2⟩, ∀p∈i,
    fits⟨ix,t,p,k.int⟩ ⇒ k.int ≡ l.int ⇒ listed ix t k p {} ≡ listed ix t l p {} = fun ix t k l p {
  let d = k.int;
  case k {
    0u64     → fun h e { qed }
    k + 1u64 →
      case l {
        0u64     → fun h e { ✂ }
        l + 1u64 →
          fun h e {
            use fits_next ix t p d {} {}; let c = d - 1u64; show k.int ≡ c;
            use listed_same ix t k l (ix.shift p 1u64) {} {}; qed } } } }
val listed_next : ∀i a, ∀ix∈indexes⟨i⟩, ∀t∈array⟨i,a⟩, ∀p∈i, ∀d∈uint64, ∀o, ∀k∈sized64⟨o⟩, k.int ≡ d ⇒
    fits⟨ix,t,p,d⟩ ⇒ ¬ d =? 0u64 ⇒
    listed ix t k p {} ≡ array_get t p :: listed ix t (sized (d - 1u64)) (ix.shift p 1u64) {} = fun ix t p d k e {
  case k {
    0u64     → fun h1 h2 { ✂ }
    l + 1u64 →
      fun h1 h2 {
        use fits_first ix t p d {}; use fits_next ix t p d {} {}; let c = d - 1u64; show l.int ≡ c;
        use listed_same ix t l (sized c) (ix.shift p 1u64) {} {}; qed } } }

// The first index of a region is not in the other ones.
val first_apart : ∀i, ∀ix∈indexes⟨i⟩, ∀q hi∈i, ∀d∈uint64, ix.leq q hi ⇒ d ≤ ix.dist q hi ⇒ ¬ d =? 0u64 ⇒
    ¬ in_region ix (ix.shift q 1u64) (d - 1u64) q = fun ix q hi d h1 h2 h3 {
  use index_apart ix q hi d {} {} {}; let q' = ix.shift q 1u64; let e = d - 1u64;
  if in_region ix q' e q { let s = region_next ix q hi q d {} {} {} {}; ✂ } else { qed } }

// If a region of [t] has the elements of a list of [a], each of them has the type [a].
val rec listed_type : ∀i a, ∀ix∈indexes⟨i⟩, ∀t∈array⟨i,any⟩, ∀o, ∀k∈sized64⟨o⟩, ∀p∈i, fits⟨ix,t,p,k.int⟩ ⇒
    ∀l∈list⟨a⟩, listed ix t k p {} ≡ l ⇒ ∀n∈index⟨i,t⟩, in_region ix p k.int n ⇒ ∃x, x∈(a | x ≡ array_get t n) =
  fun ix t k p h l e n hn {
    let d = k.int; use fits_first ix t p d {}; let hi = array_max t; let m = ix.dist p n; let y = array_get t p;
    case k {
      0u64     →
        show y :: [] ≡ l; use eq_equal d 0u64 {}; use zero_region m {}; use index_zero ix p n {} {};
        case l { [] → ✂ | x :: _ → x }
      k + 1u64 →
        use fits_next ix t p d {} {}; let c = d - 1u64; show k.int ≡ c; let p' = ix.shift p 1u64;
        let v = listed ix t k p' {}; show y :: v ≡ l;
        case l {
          []     → ✂
          x :: r →
            if ix.leq n p { use index_anti ix p n {} {}; x } else {
              let s = index_step ix p n {} {}; use s.above; use s.dist; use s.pos; use leq_pred64 m d {} {};
              listed_type ix t k p' {} r {} n {} } } } }

open blit blit_bounds blit_other
// A copy has the same elements.
val rec listed_blit : ∀i j a, ∀ix∈indexes⟨i⟩, ∀jx∈indexes⟨j⟩, ∀r∈array⟨j,a⟩, ∀t∈array⟨i,a⟩, ∀o, ∀k∈sized64⟨o⟩,
    ∀p∈i, ∀q∈j, fits⟨ix,t,p,k.int⟩ ⇒ fits⟨jx,r,q,k.int⟩ ⇒
    listed jx (blit ix jx r t k p q {} {}) k q {} ≡ listed ix t k p {} = fun ix jx r t k p q h1 h2 {
  let d = k.int; use fits_first ix t p d {}; use fits_first jx r q d {};
  let x = array_get t p; use min_set r q x; use max_set r q x; use inside_set r q x q; use get_set_same r q x;
  let r' = array_update r q x; let u = blit ix jx r t k p q {} {}; use blit_bounds ix jx r t k p q {} {};
  case k {
    0u64     → qed
    l + 1u64 →
      use fits_next ix t p d {} {}; use fits_next jx r q d {} {};
      let p' = ix.shift p 1u64; let q' = jx.shift q 1u64; let e = d - 1u64; show l.int ≡ e;
      use first_apart jx q (array_max r) d {} {} {}; use blit_other ix jx r' t l p' q' {} {} q {};
      use listed_blit ix jx r' t l p' q' {} {}; qed
  }
}
close blit blit_bounds blit_other

//// Whole arrays ////////////////////////////////////////////////////////////

val array_to_list : ∀i a, indexes⟨i⟩ ⇒ array⟨i,a⟩ ⇒ list⟨a⟩ = fun ix t {
  let p = array_min t; let q = array_max t;
  if ix.leq p q { let d = ix.dist p q; use fits_all ix t {}; listed ix t (sized d) p {} } else { [] } }

// A new array is filled if it has the elements of a list of [a].
val filled_list : ∀i a, ∀ix∈indexes⟨i⟩, ∀t∈array⟨i,any⟩, ∀l∈list⟨a⟩, array_to_list ix t ≡ l ⇒ filled⟨i,a,t⟩ =
  fun ix t l h n {
    let p = array_min t; let q = array_max t; use ix.bounds t n;
    if ix.leq p q { if ix.leq p n {
      let d = ix.dist p q; use fits_all ix t {}; use dist_leq ix p q n {} {}; listed_type ix t (sized d) p {} l {} n {}
    } else { ✂ } } else { use index_trans ix p n q {} {}; ✂ } }

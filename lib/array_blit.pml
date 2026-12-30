// Copy of a region of an array to another one, for all the types of indexes: they may be different for
// the two arrays. A region has [d + 1] elements from the index [p].
include lib.bool
include lib.nat
include lib.nat_proofs
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.array
include lib.index

type fits⟨ix:τ,t:τ,p:τ,d:τ⟩ = ((ix.leq (array_min t) p && ix.leq p (array_max t)) && d ≤ ix.dist p (array_max t)) ≡ true

val fits_first : ∀i a, ∀ix∈indexes⟨i⟩, ∀t∈array⟨i,a⟩, ∀p∈i, ∀d∈uint64, fits⟨ix,t,p,d⟩ ⇒ inside t p =
  fun ix t p d h { use ix.bounds t p; qed }

val fits_next : ∀i a, ∀ix∈indexes⟨i⟩, ∀t∈array⟨i,a⟩, ∀p∈i, ∀d∈uint64, (d =? 0u64) ≡ false ⇒ fits⟨ix,t,p,d⟩ ⇒
    fits⟨ix,t,ix.shift p 1u64,d - 1u64⟩ = fun ix t p d h1 h2 {
  let hi = array_max t; use index_apart ix p hi d {} {} {}; let s = index_step ix p hi {} {};
  use s.below; use s.above; use s.dist; let q = ix.shift p 1u64;
  use index_trans ix (array_min t) p q {} {}; use leq_pred64 d (ix.dist p hi) {} {}; qed }

//// Copy ////////////////////////////////////////////////////////////////////

val rec #loop blit : ∀i j a, ∀ix∈indexes⟨i⟩, ∀jx∈indexes⟨j⟩, ∀r∈array⟨j,a⟩, ∀t∈array⟨i,a⟩, ∀o, ∀k∈sized64⟨o⟩,
    ∀p∈i, ∀q∈j, fits⟨ix,t,p,k.int⟩ ⇒ fits⟨jx,r,q,k.int⟩ ⇒
    array⟨j,a⟩ = fun ix jx r t k p q h1 h2 {
  let d = k.int; use fits_first ix t p d {}; use fits_first jx r q d {};
  let x = array_get t p; use min_set r q x; use max_set r q x;
  let r' = array_update r q x;
  case k {
    0u64     → r'
    l + 1u64 →
      use fits_next ix t p d {} {};
      use fits_next jx r q d {} {};
      let p' = ix.shift p 1u64; let q' = jx.shift q 1u64; let e = d - 1u64; show l.int ≡ e;
      blit ix jx r' t l p' q' {} {}
  }
}

//// Laws ////////////////////////////////////////////////////////////////////

type bounds_of⟨u:τ,r:τ⟩ = { min : array_min u ≡ array_min r ; max : array_max u ≡ array_max r }
val rec blit_bounds : ∀i j a, ∀ix∈indexes⟨i⟩, ∀jx∈indexes⟨j⟩, ∀r∈array⟨j,a⟩, ∀t∈array⟨i,a⟩, ∀o, ∀k∈sized64⟨o⟩,
    ∀p∈i, ∀q∈j, fits⟨ix,t,p,k.int⟩ ⇒ fits⟨jx,r,q,k.int⟩ ⇒
    bounds_of⟨blit ix jx r t k p q {} {},r⟩ = fun ix jx r t k p q h1 h2 {
  let d = k.int; use fits_first ix t p d {}; use fits_first jx r q d {};
  let x = array_get t p; use min_set r q x; use max_set r q x; use inside_set r q x q;
  let r' = array_update r q x;
  case k {
    0u64     → { min = {}, max = {} }
    l + 1u64 →
      use fits_next ix t p d {} {};
      use fits_next jx r q d {} {};
      let p' = ix.shift p 1u64; let q' = jx.shift q 1u64; let e = d - 1u64; show l.int ≡ e;
      let b = blit_bounds ix jx r' t l p' q' {} {}; use b.min; use b.max;
      { min = {}, max = {} }
  }
}

// Is [k] in the region of [d + 1] elements from [q]?
val in_region : ∀j, indexes⟨j⟩ ⇒ j ⇒ uint64 ⇒ j ⇒ bool = fun jx q d k { jx.leq q k && jx.dist q k ≤ d }

val region_first : ∀j, ∀jx∈indexes⟨j⟩, ∀q∈j, ∀d∈uint64, in_region jx q d q = fun jx q d {
  use index_refl jx q; use index_self jx q; use to_nat_zero; use leq_nat 0u64 d; use zero_leq (to_nat d); qed }
// The region without its first index [q], where [hi] is after it.
// The region without its first index [q].
type later⟨jx:τ,q:τ,d:τ,n:τ⟩ = { inside : in_region jx q d n ; apart : jx.leq n q ≡ false
  ; dist : jx.dist (jx.shift q 1u64) n ≡ jx.dist q n - 1u64 }
val region_next : ∀j, ∀jx∈indexes⟨j⟩, ∀q hi n∈j, ∀d∈uint64, jx.leq q hi ⇒ jx.leq hi q ≡ false ⇒
    (d =? 0u64) ≡ false ⇒ in_region jx (jx.shift q 1u64) (d - 1u64) n ⇒ later⟨jx,q,d,n⟩ =
  fun jx q hi n d h1 h2 h3 h {
    let z = jx.shift q 1u64; let s = index_step jx q hi {} {}; use s.code; use s.below;
    let a = jx.code q; use jx.order q hi; use jx.order hi q; use not_leq_lt a (jx.code hi) {};
    use next_index a (jx.code hi) {}; let b = a + 1u64; use lt_not_leq64 a b {}; use jx.order z q;
    show jx.code z ≡ b; show jx.leq z q ≡ false;
    let l = d - 1u64; show in_region jx z l n;
    if jx.leq z n {
      use index_trans jx q z n {} {};
      if jx.leq n q { use index_trans jx z n q {} {}; ✂ } else {
        let t = index_step jx q n {} {}; use t.dist; use t.pos;
        use leq_succ64 d (jx.dist q n) {} {} {}; { inside = {}, apart = {}, dist = {} } }
    } else { ✂ }
  }

// The other elements do not change.
val rec blit_other : ∀i j a, ∀ix∈indexes⟨i⟩, ∀jx∈indexes⟨j⟩, ∀r∈array⟨j,a⟩, ∀t∈array⟨i,a⟩, ∀o, ∀k∈sized64⟨o⟩,
    ∀p∈i, ∀q∈j, fits⟨ix,t,p,k.int⟩ ⇒ fits⟨jx,r,q,k.int⟩ ⇒ ∀n∈index⟨j,r⟩, in_region jx q k.int n ≡ false ⇒
    array_get (blit ix jx r t k p q {} {}) n ≡ array_get r n = fun ix jx r t k p q h1 h2 n h {
  let d = k.int; use fits_first ix t p d {}; use fits_first jx r q d {};
  let x = array_get t p; use min_set r q x; use max_set r q x; use inside_set r q x n;
  let r' = array_update r q x; use region_first jx q d;
  use get_set_other r q x n (fun e { ✂ });
  case k {
    0u64     → qed
    l + 1u64 →
      use fits_next ix t p d {} {}; use fits_next jx r q d {} {};
      let hi = array_max r; use index_apart jx q hi d {} {} {}; let p' = ix.shift p 1u64; let q' = jx.shift q 1u64;
      let e = d - 1u64; show l.int ≡ e;
      if in_region jx q' e n { let s = region_next jx q hi n d {} {} {} {}; ✂ } else {
        use blit_other ix jx r' t l p' q' {} {} n {}; qed }
  }
}

// The elements of the region.
val rec blit_get : ∀i j a, ∀ix∈indexes⟨i⟩, ∀jx∈indexes⟨j⟩, ∀r∈array⟨j,a⟩, ∀t∈array⟨i,a⟩, ∀o, ∀k∈sized64⟨o⟩,
    ∀p∈i, ∀q∈j, fits⟨ix,t,p,k.int⟩ ⇒ fits⟨jx,r,q,k.int⟩ ⇒ ∀n∈index⟨j,r⟩, in_region jx q k.int n ⇒
    array_get (blit ix jx r t k p q {} {}) n ≡ array_get t (ix.shift p (jx.dist q n)) =
  fun ix jx r t k p q h1 h2 n h {
    let d = k.int; use fits_first ix t p d {}; use fits_first jx r q d {}; let top = array_max t; let hi = array_max r;
    let x = array_get t p; use min_set r q x; use max_set r q x; use inside_set r q x n; use get_set_same r q x;
    let r' = array_update r q x; use shift_zero ix p top {}; use index_self jx q; let m = jx.dist q n;
    case k {
      0u64     →
        use eq_equal d 0u64 {}; use zero_region m {}; use index_zero jx q n {} {}; qed
      l + 1u64 →
        use fits_next ix t p d {} {}; use fits_next jx r q d {} {};
        let p' = ix.shift p 1u64; let q' = jx.shift q 1u64; let e = d - 1u64; show l.int ≡ e;
        use index_apart ix p top d {} {} {}; use index_apart jx q hi d {} {} {};
        if jx.leq n q {
          use index_anti jx q n {} {}; show m ≡ 0u64;
          if in_region jx q' e q { let s = region_next jx q hi q d {} {} {} {}; ✂ } else {
            use blit_other ix jx r' t l p' q' {} {} q {}; qed }
        } else {
          let s = index_step jx q n {} {}; use s.above; use s.dist; use s.pos; let m1 = m - 1u64;
          use leq_pred64 m d {} {}; use leq_trans64 m d (ix.dist p top) {} {};
          use shift_next ix p top m {} {} {} {}; let u = ix.shift p' m1; let v = ix.shift p m; show u ≡ v;
          use blit_get ix jx r' t l p' q' {} {} n {}; qed
        }
    }
  }

//// In an existing array ////////////////////////////////////////////////////

// Copy [d + 1] elements of [t], from the index [p], to the indexes of [r] that start at
// [q]. The result is [r], in place, and it does not change if a region is not in its array. The arrays
// must be different: the compiler checks it, as the elements of [t] are read after the first changes.
val array_blit : ∀i j a, indexes⟨i⟩ ⇒ indexes⟨j⟩ ⇒ array⟨i,a⟩ ⇒ i ⇒ array⟨j,a⟩ ⇒ j ⇒ uint64 ⇒ array⟨j,a⟩ =
  fun ix jx t p r q d {
    if (ix.leq (array_min t) p && ix.leq p (array_max t)) && d ≤ ix.dist p (array_max t) {
      if (jx.leq (array_min r) q && jx.leq q (array_max r)) && d ≤ jx.dist q (array_max r) {
        blit ix jx r t (sized d) p q {} {}
      } else { r }
    } else { r }
  }
close blit blit_bounds blit_other blit_get

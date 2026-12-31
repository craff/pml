// Move a region of an array to another place in the same array, for all the types of indexes. The two regions may
// overlap: the elements are copied from the first one, or from the last one.
include lib.bool
include lib.nat
include lib.nat_proofs
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.array
include lib.index
include lib.array_ops
include lib.array_blit

//// To a smaller index //////////////////////////////////////////////////////

val rec #loop move_down : ∀i a, ∀ix∈indexes⟨i⟩, ∀t∈array⟨i,a⟩, ∀o, ∀k∈sized64⟨o⟩, ∀p q∈i,
    fits⟨ix,t,p,k.int⟩ ⇒ fits⟨ix,t,q,k.int⟩ ⇒ array⟨i,a⟩ = fun ix t k p q h1 h2 {
  let d = k.int; use fits_first ix t p d {}; use fits_first ix t q d {};
  let x = array_get t p; use min_set t q x; use max_set t q x;
  let u = array_update t q x;
  case k {
    0u64     → u
    l + 1u64 →
      use fits_next ix t p d {} {}; use fits_next ix t q d {} {};
      let p' = ix.shift p 1u64; let q' = ix.shift q 1u64; let e = d - 1u64; show l.int ≡ e;
      move_down ix u l p' q' {} {}
  }
}

open blit
// The elements that remain to be read are the ones of [t].
type agree⟨i,ix:τ,r:τ,t:τ,p:τ,d:τ⟩ = ∀n∈index⟨i,r⟩, in_region ix p d n ⇒ array_get r n ≡ array_get t n
// It is the same as a copy of the elements of [t], so the laws are the ones of [blit].
val rec move_down_blit : ∀i a, ∀ix∈indexes⟨i⟩, ∀r t∈array⟨i,a⟩, ∀o, ∀k∈sized64⟨o⟩, ∀p q∈i,
    fits⟨ix,r,p,k.int⟩ ⇒ fits⟨ix,r,q,k.int⟩ ⇒ fits⟨ix,t,p,k.int⟩ ⇒ ix.leq q p ⇒ agree⟨i,ix,r,t,p,k.int⟩ ⇒
    move_down ix r k p q {} {} ≡ blit ix ix r t k p q {} {} = fun ix r t k p q h1 h2 h3 h g {
  let d = k.int; use fits_first ix r p d {}; use fits_first ix r q d {}; use fits_first ix t p d {};
  use region_first ix p d; let x = array_get r p; show x ≡ array_get t p using { g p {} }; use min_set r q x; use max_set r q x;
  let u = array_update r q x;
  case k {
    0u64     → qed
    l + 1u64 →
      use fits_next ix r p d {} {}; use fits_next ix r q d {} {}; use fits_next ix t p d {} {};
      let hi = array_max r; use index_apart ix p hi d {} {} {}; use index_apart ix q hi d {} {} {};
      let p' = ix.shift p 1u64; let q' = ix.shift q 1u64; let e = d - 1u64; show l.int ≡ e;
      let s = index_step ix p hi {} {}; use s.below;
      show ix.leq q' p' using {
        if ix.leq p q { use index_anti ix p q {} {}; use index_refl ix p'; qed }
        else { use index_next_leq ix q p {}; index_trans ix q' p p' {} {} } };
      let i such that ix : indexes⟨i⟩;
      let next : agree⟨i,ix,u,t,p',e⟩ = fun n hn {
        use inside_set r q x n; let s = region_next ix p hi n d {} {} {} {}; use s.inside; use s.apart;
        use get_set_other r q x n (fun e { ✂ }); use g n {}; qed };
      use move_down_blit ix u t l p' q' {} {} {} {} next; qed
  }
}
close blit

//// To a greater index //////////////////////////////////////////////////////

val fits_last : ∀i a, ∀ix∈indexes⟨i⟩, ∀t∈array⟨i,a⟩, ∀p∈i, ∀d∈uint64, fits⟨ix,t,p,d⟩ ⇒ inside t (ix.shift p d) =
  fun ix t p d h {
    let lo = array_min t; let hi = array_max t; let q = ix.shift p d; let s = index_shift ix p hi d {} {};
    use s.below; use s.above; use index_trans ix lo p q {} {}; use ix.bounds t q; qed }

val rec #loop move_up : ∀i a, ∀ix∈indexes⟨i⟩, ∀t∈array⟨i,a⟩, ∀o, ∀k∈sized64⟨o⟩, ∀p q∈i,
    fits⟨ix,t,p,k.int⟩ ⇒ fits⟨ix,t,q,k.int⟩ ⇒ array⟨i,a⟩ = fun ix t k p q h1 h2 {
  let d = k.int; use fits_last ix t p d {}; use fits_last ix t q d {}; let m = ix.shift q d;
  let x = array_get t (ix.shift p d); use min_set t m x; use max_set t m x;
  let u = array_update t m x;
  case k {
    0u64     → u
    l + 1u64 →
      let e = d - 1u64; show l.int ≡ e; use leq_pred_self d {};
      use fits_less ix u p d e {} {}; use fits_less ix u q d e {} {};
      move_up ix u l p q {} {}
  }
}

val rec move_up_bounds : ∀i a, ∀ix∈indexes⟨i⟩, ∀t∈array⟨i,a⟩, ∀o, ∀k∈sized64⟨o⟩, ∀p q∈i,
    fits⟨ix,t,p,k.int⟩ ⇒ fits⟨ix,t,q,k.int⟩ ⇒ has_bounds⟨move_up ix t k p q {} {},array_min t,array_max t⟩ =
  fun ix t k p q h1 h2 {
    let d = k.int; use fits_last ix t p d {}; use fits_last ix t q d {}; let m = ix.shift q d;
    let x = array_get t (ix.shift p d); use min_set t m x; use max_set t m x;
    let u = array_update t m x;
    case k {
      0u64     → qed
      l + 1u64 →
        let e = d - 1u64; show l.int ≡ e; use leq_pred_self d {};
        use fits_less ix u p d e {} {}; use fits_less ix u q d e {} {};
        use move_up_bounds ix u l p q {} {}; qed
    }
  }

// The last index of a region is in this region, and not in the region without it.
val region_last : ∀i, ∀ix∈indexes⟨i⟩, ∀q hi∈i, ∀d∈uint64, ix.leq q hi ⇒ d ≤ ix.dist q hi ⇒
    in_region ix q d (ix.shift q d) = fun ix q hi d h1 h2 {
  let s = index_shift ix q hi d {} {}; use s.below; use s.dist; use leq_refl64 d; qed }

// The other elements do not change.
val rec move_up_other : ∀i a, ∀ix∈indexes⟨i⟩, ∀t∈array⟨i,a⟩, ∀o, ∀k∈sized64⟨o⟩, ∀p q∈i,
    fits⟨ix,t,p,k.int⟩ ⇒ fits⟨ix,t,q,k.int⟩ ⇒ ∀n∈index⟨i,t⟩, ¬ in_region ix q k.int n ⇒
    array_get (move_up ix t k p q {} {}) n ≡ array_get t n = fun ix t k p q h1 h2 n h {
  let d = k.int; use fits_last ix t p d {}; use fits_last ix t q d {}; let m = ix.shift q d;
  let x = array_get t (ix.shift p d); use min_set t m x; use max_set t m x; use inside_set t m x n;
  let u = array_update t m x; use region_last ix q (array_max t) d {} {};
  use get_set_other t m x n (fun e { ✂ });
  case k {
    0u64     → qed
    l + 1u64 →
      let e = d - 1u64; show l.int ≡ e; use leq_pred_self d {};
      use fits_less ix u p d e {} {}; use fits_less ix u q d e {} {};
      let c = ix.dist q n;
      if in_region ix q e n { use leq_trans64 c e d {} {}; show in_region ix q d n; ✂ } else {
        use move_up_other ix u l p q {} {} n {}; qed }
  }
}

// The elements that are read later are not the one that is written.
val apart_later : ∀i, ∀ix∈indexes⟨i⟩, ∀p q hi∈i, ∀d m∈uint64, ix.leq p q ⇒ ix.leq q hi ⇒ d ≤ ix.dist q hi ⇒
    m ≤ ix.dist p hi ⇒ ¬ d ≤ m ⇒ ix.shift p m ≡ ix.shift q d ⇒ ∀x, x = fun ix p q hi d m h1 h2 h3 h4 h5 e {
  let u = ix.shift q d; let s = index_shift ix q hi d {} {}; use index_trans ix p q hi {} {};
  let s' = index_shift ix p hi m {} {}; use s.dist; use s.below; use s'.dist; use index_refl ix u;
  use dist_inside ix p u q u {} {} {}; ✂ }

// The elements of the region.
val rec move_up_get : ∀i a, ∀ix∈indexes⟨i⟩, ∀t∈array⟨i,a⟩, ∀o, ∀k∈sized64⟨o⟩, ∀p q∈i,
    fits⟨ix,t,p,k.int⟩ ⇒ fits⟨ix,t,q,k.int⟩ ⇒ ix.leq p q ⇒ ∀n∈index⟨i,t⟩, in_region ix q k.int n ⇒
    array_get (move_up ix t k p q {} {}) n ≡ array_get t (ix.shift p (ix.dist q n)) =
  fun ix t k p q h1 h2 h n hn {
    let d = k.int; use fits_last ix t p d {}; use fits_last ix t q d {}; let m = ix.shift q d; let hi = array_max t;
    let r = ix.shift p d; let x = array_get t r; use min_set t m x; use max_set t m x; use inside_set t m x n;
    let u = array_update t m x; let c = ix.dist q n; use shift_dist ix q n {}; use get_set_same t m x;
    case k {
      0u64     → use eq_equal d 0u64 {}; use zero_region c {}; qed
      l + 1u64 →
        let e = d - 1u64; show l.int ≡ e; use leq_pred_self d {};
        use fits_less ix u p d e {} {}; use fits_less ix u q d e {} {};
        use before_leq c d {};
        if d ≤ c {
          show ¬ c ≤ e; show ¬ in_region ix q e n; use leq_anti64 c d {} {}; show n ≡ m;
          use move_up_other ix u l p q {} {} n {}; qed
        } else {
          let v = ix.shift p c; use leq_trans64 c d (ix.dist p hi) {} {}; use fits_less ix t p d c {} {};
          use fits_last ix t p c {}; show ix.leq q hi; show d ≤ ix.dist q hi; show c ≤ ix.dist p hi;
          use get_set_other t m x v (fun s { apart_later ix p q hi d c {} {} {} {} {} s });
          use move_up_get ix u l p q {} {} {} n {}; qed
        }
    }
  }

//// Both directions /////////////////////////////////////////////////////////

// Move the [d + 1] elements from the index [p] to the indexes from [q], in place. The array does not change if one of the
// regions is not inside.
val array_move : ∀i a, indexes⟨i⟩ ⇒ array⟨i,a⟩ ⇒ i ⇒ i ⇒ uint64 ⇒ array⟨i,a⟩ = fun ix t p q d {
  let lo = array_min t; let hi = array_max t;
  if (ix.leq lo p && ix.leq p hi) && d ≤ ix.dist p hi {
    if (ix.leq lo q && ix.leq q hi) && d ≤ ix.dist q hi {
      if ix.leq q p { move_down ix t (sized d) p q {} {} } else { move_up ix t (sized d) p q {} {} }
    } else { t }
  } else { t }
}

val move_bounds : ∀i a, ∀ix∈indexes⟨i⟩, ∀t∈array⟨i,a⟩, ∀p q∈i, ∀d∈uint64,
    fits⟨ix,t,p,d⟩ ⇒ fits⟨ix,t,q,d⟩ ⇒ has_bounds⟨array_move ix t p q d,array_min t,array_max t⟩ = fun ix t p q d h1 h2 {
  let k = sized d;
  if ix.leq q p { use move_down_blit ix t t k p q {} {} {} {} (fun n h { qed }); use blit_bounds ix ix t t k p q {} {}; qed }
  else { use move_up_bounds ix t k p q {} {}; qed } }
val move_get : ∀i a, ∀ix∈indexes⟨i⟩, ∀t∈array⟨i,a⟩, ∀p q∈i, ∀d∈uint64,
    fits⟨ix,t,p,d⟩ ⇒ fits⟨ix,t,q,d⟩ ⇒ ∀n∈index⟨i,t⟩,
    array_get (array_move ix t p q d) n ≡ array_get t (if in_region ix q d n { ix.shift p (ix.dist q n) } else { n }) =
  fun ix t p q d h1 h2 n {
    let k = sized d; let b = in_region ix q d n;
    if ix.leq q p {
      use move_down_blit ix t t k p q {} {} {} {} (fun n h { qed });
      if b { use blit_get ix ix t t k p q {} {} n {}; qed } else { use blit_other ix ix t t k p q {} {} n {}; qed }
    } else {
      use index_total ix q p {};
      if b { use move_up_get ix t k p q {} {} {} n {}; qed } else { use move_up_other ix t k p q {} {} n {}; qed } } }
close move_down move_up move_down_blit move_up_bounds move_up_other move_up_get

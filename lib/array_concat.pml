// Extraction and concatenation: new arrays that are filled by copies, for all the types of indexes.
include lib.bool
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.array
include lib.index
include lib.array_blit
include lib.array_fill

open blit_bounds blit_other blit_get
// The indexes of a region are in the array.
val region_inside : ∀i a, ∀ix∈indexes⟨i⟩, ∀t∈array⟨i,a⟩, ∀p∈i, ∀d m∈uint64, fits⟨ix,t,p,d⟩ ⇒ m ≤ d ⇒
    inside t (ix.shift p m) = fun ix t p d m h1 h2 {
  let hi = array_max t; use leq_trans64 m d (ix.dist p hi) {} {}; let s = index_shift ix p hi m {} {};
  let q = ix.shift p m; use s.below; use s.above; use ix.bounds t q;
  use index_trans ix (array_min t) p q {} {}; qed }

// Any index of [r] is in the copied region: the elements are the ones of [t].
val copied : ∀i a, ∀ix∈indexes⟨i⟩, ∀r∈array⟨i,any⟩, ∀t∈array⟨i,a⟩, ∀p q k∈i, ∀d∈uint64,
    ∀h1∈fits⟨ix,t,p,d⟩, ∀h2∈fits⟨ix,r,q,d⟩, inside r k ⇒ in_region ix q d k ⇒
    ∃x, x∈(a | x ≡ array_get (blit ix ix r t (sized d) p q {} {}) k) = fun ix r t p q k d h1 h2 h3 h4 {
  let m = ix.dist q k; use region_inside ix t p d m {} {};
  use blit_get ix ix r t (sized d) p q {} {} k {}; array_get t (ix.shift p m) }

//// Extraction //////////////////////////////////////////////////////////////

// The [d + 1] elements from the index [p], with the indexes from [q] to [e].
val region : ∀i a, ∀ix∈indexes⟨i⟩, ∀t∈array⟨i,a⟩, ∀p∈i, ∀d∈uint64, fits⟨ix,t,p,d⟩ ⇒
    ∀q e∈i, ix.leq q e ⇒ ix.dist q e ≡ d ⇒ array⟨i,a⟩ = fun ix t p d h q e h1 h2 {
  let i such that ix : indexes⟨i⟩; let a such that t : array⟨i,a⟩;
  let r0 = ix.new t q e; let b = new_bounds ix t q e {}; use b.min; use b.max;
  use index_refl ix q; use leq_refl64 d;
  let r = blit ix ix r0 t (sized d) p q {} {};
  let c = blit_bounds ix ix r0 t (sized d) p q {} {}; use c.min; use c.max;
  let g : filled⟨i,a,r⟩ = fun k {
    use ix.bounds r k; use ix.bounds r0 k; use dist_leq ix q e k {} {};
    copied ix r0 t p q k d {} {} {} {} };
  array_filled ix r {} g
}

// The elements with an index between [i] and [j], if they exist. The first index of the result is [q],
// and it is empty if there are not enough indexes after it.
val array_sub : ∀i a, indexes⟨i⟩ ⇒ array⟨i,a⟩ ⇒ i ⇒ i ⇒ i ⇒ array⟨i,a⟩ = fun ix t i j q {
  let first = array_min t; let last = array_max t;
  let lo = if ix.leq first i { i } else { first };
  let hi = if ix.leq j last { j } else { last };
  if (ix.leq first lo && ix.leq lo last) && (ix.leq lo hi && ix.leq hi last) {
    let d = ix.dist lo hi;
    if d ≤ ix.dist q ix.last {
      use ix.top q; let s = index_shift ix q ix.last d {} {}; use s.below; use s.dist;
      use dist_leq ix lo last hi {} {};
      region ix t lo d {} q (ix.shift q d) {} {}
    } else { array_empty ix }
  } else { array_empty ix }
}

//// Concatenation ///////////////////////////////////////////////////////////

// The first index of the second array is [q], and [e] is the last one of the result.
type after⟨ix:τ,t:τ,q:τ,d:τ,e:τ⟩ = { next : q ≡ ix.shift (array_max t) 1u64 ; code : ix.code q ≡ ix.code (array_max t) + 1u64
  ; below : ix.leq (array_max t) q ; apart : ix.leq q (array_max t) ≡ false ; last : ix.leq q e ; size : ix.dist q e ≡ d }
val append : ∀i a, ∀ix∈indexes⟨i⟩, ∀t u∈array⟨i,a⟩, ∀q e∈i, ∀d∈uint64, ix.leq (array_min t) (array_max t) ⇒
    fits⟨ix,u,array_min u,d⟩ ⇒ after⟨ix,t,q,d,e⟩ ⇒ array⟨i,a⟩ = fun ix t u q e d h1 h2 h {
  let i such that ix : indexes⟨i⟩; let a such that t : array⟨i,a⟩;
  let lo = array_min t; let last = array_max t; let p = array_min u; let c = ix.dist lo last;
  use h.below; use h.apart; use h.last; use h.size; use h.next;
  use index_refl ix lo; use index_refl ix q; use leq_refl64 c; use leq_refl64 d;
  use index_trans ix lo last q {} {}; use index_trans ix last q e {} {}; use index_trans ix lo q e {} {};
  use dist_leq ix lo e last {} {};
  let r0 = ix.new t lo e; let b0 = new_bounds ix t lo e {}; use b0.min; use b0.max;
  let r1 = blit ix ix r0 t (sized c) lo lo {} {};
  let b1 = blit_bounds ix ix r0 t (sized c) lo lo {} {}; use b1.min; use b1.max;
  let r = blit ix ix r1 u (sized d) p q {} {};
  let b2 = blit_bounds ix ix r1 u (sized d) p q {} {}; use b2.min; use b2.max;
  let g : filled⟨i,a,r⟩ = fun k {
    use ix.bounds r k; use ix.bounds r0 k; use ix.bounds r1 k;
    if ix.leq k last {
      if ix.leq q k { use index_trans ix q k last {} {}; ✂ } else {
        use blit_other ix ix r1 u (sized d) p q {} {} k {}; use dist_leq ix lo last k {} {};
        copied ix r0 t lo lo k c {} {} {} {} }
    } else {
      use index_total ix k last {}; use index_next_leq ix last k {}; use dist_leq ix q e k {} {};
      copied ix r1 u p q k d {} {} {} {} }
  };
  array_filled ix r {} g
}

// The elements of [t] keep their indexes, and the ones of [u] are after them. If there are
// more elements than indexes, the result is [t].
val array_concat : ∀i a, indexes⟨i⟩ ⇒ array⟨i,a⟩ ⇒ array⟨i,a⟩ ⇒ array⟨i,a⟩ = fun ix t u {
  let last = array_max t; let p = array_min u; let hi = array_max u;
  if ix.leq (array_min t) last {
    if ix.leq p hi {
      if ix.leq ix.last last { t } else {
        use ix.top last; let s = index_step ix last ix.last {} {}; let a = next_apart ix last ix.last {} {};
        let q = ix.shift last 1u64; let d = ix.dist p hi;
        if d ≤ ix.dist q ix.last {
          let m = index_shift ix q ix.last d {} {}; use index_refl ix p; use leq_refl64 d;
          append ix t u q (ix.shift q d) d {} {}
            { next = {}, code = s.code, below = s.below, apart = a, last = m.below, size = m.dist }
        } else { t }
      }
    } else { t }
  } else { u }
}
close region append copied blit_bounds blit_other blit_get

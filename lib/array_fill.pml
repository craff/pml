// New arrays: their bounds, and the ones that are filled after their creation, for all the types of
// indexes.
include lib.bool
include lib.uint64
include lib.array
include lib.index

type range⟨ix:τ,i:ο,lo:τ,hi:τ⟩ = ∃k, k∈((i | ix.leq lo k) | ix.leq k hi)

//// Bounds //////////////////////////////////////////////////////////////////

type has_bounds⟨t:τ,lo:τ,hi:τ⟩ = { min : array_min t ≡ lo ; max : array_max t ≡ hi }
// The bounds of an array are given by its indexes, if there is one.
val find_bounds : ∀i a, ∀ix∈indexes⟨i⟩, ∀lo hi∈i, ∀t∈array⟨i,a⟩,
    (∀k∈i, inside t k ≡ (ix.leq lo k && ix.leq k hi)) ⇒ ix.leq lo hi ⇒ has_bounds⟨t,lo,hi⟩ =
  fun ix lo hi t f h {
    let m = array_min t; let l = array_max t;
    use index_refl ix lo; use index_refl ix hi; f lo; f hi; use ix.bounds t lo; use ix.bounds t hi;
    if ix.leq m lo { if ix.leq lo l {
      use index_trans ix m lo l {} {}; use index_refl ix m; use index_refl ix l;
      f m; f l; use ix.bounds t m; use ix.bounds t l;
      if ix.leq lo m { if ix.leq l hi { if ix.leq hi l {
        use index_anti ix m lo {} {}; use index_anti ix l hi {} {}; { min = {}, max = {} }
      } else { ✂ } } else { ✂ } } else { ✂ }
    } else { ✂ } } else { ✂ } }

val init_bounds : ∀i a, ∀ix∈indexes⟨i⟩, ∀lo hi∈i, ∀f∈(range⟨ix,i,lo,hi⟩ ⇒ a), ix.leq lo hi ⇒
    has_bounds⟨ix.init lo hi f,lo,hi⟩ = fun ix lo hi f h {
  let i such that ix : indexes⟨i⟩; let t = ix.init lo hi f;
  let g : (∀k∈i, inside t k ≡ (ix.leq lo k && ix.leq k hi)) = fun k { ix.inside_init lo hi f k };
  find_bounds ix lo hi t g {} }
val new_bounds : ∀i a, ∀ix∈indexes⟨i⟩, ∀t∈array⟨i,a⟩, ∀lo hi∈i, ix.leq lo hi ⇒
    has_bounds⟨ix.new t lo hi,lo,hi⟩ = fun ix t lo hi h {
  let i such that ix : indexes⟨i⟩; let u = ix.new t lo hi;
  let g : (∀k∈i, inside u k ≡ (ix.leq lo k && ix.leq k hi)) = fun k { ix.inside_new t lo hi k };
  find_bounds ix lo hi u g {} }

// An array without any index.
val array_empty : ∀i a, indexes⟨i⟩ ⇒ array⟨i,a⟩ = fun ix {
  use ix.several; ix.init ix.last ix.first (fun k { use index_trans ix ix.last k ix.first {} {}; ✂ }) }

//// Arrays that are filled after their creation /////////////////////////////

// If all the elements have the type [a], the array is an array of [a]: it is equal to an array that is
// built by [init]. Nothing is computed.
type filled⟨i,a,t:τ⟩ = ∀k∈index⟨i,t⟩, ∃x, x∈(a | x ≡ array_get t k)

val eq_init : ∀i a, ∀ix∈indexes⟨i⟩, ∀t∈array⟨i,any⟩, ∀lo hi∈i, ∀f∈(range⟨ix,i,lo,hi⟩ ⇒ a),
    has_bounds⟨t,lo,hi⟩ ⇒ ix.leq lo hi ⇒ (∀k∈range⟨ix,i,lo,hi⟩, f k ≡ array_get t k) ⇒
    t ≡ ix.init lo hi f = fun ix t lo hi f b h e {
  let i such that ix : indexes⟨i⟩; let u = ix.init lo hi f; use b.min; use b.max; let c = init_bounds ix lo hi f {}; use c.min; use c.max;
  let g : (∀k∈index⟨i,t⟩, array_get t k ≡ array_get u k) = fun k {
    use ix.bounds t k; use ix.get_init lo hi f k; use e k; qed };
  use array_ext t u {} {} g; qed
}
val array_filled : ∀i a, ∀ix∈indexes⟨i⟩, ∀t∈array⟨i,any⟩, ix.leq (array_min t) (array_max t) ⇒
    filled⟨i,a,t⟩ ⇒ array⟨i,a⟩ = fun ix t ne h {
  let i such that ix : indexes⟨i⟩; let a such that h : filled⟨i,a,t⟩;
  let lo = array_min t; let hi = array_max t;
  let f : (range⟨ix,i,lo,hi⟩ ⇒ a) = fun k { use ix.bounds t k; h k };
  check { ix.init lo hi f } for { t } because {
    let g : (∀k∈range⟨ix,i,lo,hi⟩, f k ≡ array_get t k) = fun k { use ix.bounds t k; let x = h k; qed };
    use eq_init ix t lo hi f { min = {}, max = {} } {} g; qed }
}

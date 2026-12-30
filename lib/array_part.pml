// Parts of arrays. A part is the same block as the whole array: nothing is copied, and its
// bounds do not exist at execution. The types give them, to be sure that a program only uses
// its part, but a program can not compute them.
include lib.bool
include lib.uint64
include lib.uint8
include lib.uint16
include lib.uint32
include lib.float64
include lib.float32
include lib.array
include lib.index
include lib.array_fill

// A part with these bounds.
type between_part⟨i,a,lo:τ,hi:τ⟩ = ∃t, t∈((part⟨i,a⟩ | array_min t ≡ lo) | array_max t ≡ hi)
val inside_bounds : ∀i a, ∀ix∈indexes⟨i⟩, ∀lo hi∈i, ∀t∈between_part⟨i,a,lo,hi⟩, ∀k∈i,
    ix.leq lo k ⇒ ix.leq k hi ⇒ inside t k = fun ix lo hi t k h1 h2 { use ix.bounds t k; qed }

//// Change of an element ////////////////////////////////////////////////////

val part_set : ∀i a, ∀t∈part⟨i,a⟩, index⟨i,t⟩ ⇒ a ⇒ part⟨i,a⟩ = primitive part_set
// So [part_set] has the laws of [array_set], in lib/array.pml.
val set_part : ∀i a, ∀t∈part⟨i,a⟩, ∀k∈index⟨i,t⟩, ∀x∈a, part_set t k x ≡ array_set t k x =
  fun t k x { axiom }
// The update is always in place, and two threads may update the two parts of an array.
val part_update : ∀i a, ∀lo hi:τ, ∀t∈between_part⟨i,a,lo,hi⟩, index⟨i,t⟩ ⇒ a ⇒ between_part⟨i,a,lo,hi⟩ =
  fun t k x {
    use set_part t k x; use min_set t k x; use max_set t k x;
    check { primitive part_set t k x } for { update t (primitive part_set t k x) } because { qed } }
val update_part : ∀i a, ∀lo hi:τ, ∀t∈between_part⟨i,a,lo,hi⟩, ∀k∈index⟨i,t⟩, ∀x∈a,
    part_update t k x ≡ array_set t k x = fun t k x {
  use set_part t k x; use min_set t k x; use max_set t k x; qed }

//// Two parts next to each other ////////////////////////////////////////////

// The first part is from [lo] to [c], and the second one is from [m] to [hi].
type cuts⟨ix:τ,lo:τ,c:τ,m:τ,hi:τ⟩ =
  ((({} | ix.leq lo c) | ix.leq m hi) | ix.leq m c ≡ false) | m ≡ ix.shift c 1u64
val cut_after : ∀i, ∀ix∈indexes⟨i⟩, ∀lo c hi∈i, ix.leq lo c ⇒ ix.leq hi c ≡ false ⇒
    cuts⟨ix,lo,c,ix.shift c 1u64,hi⟩ = fun ix lo c hi h1 h2 {
  use index_total ix hi c {}; let s = index_step ix c hi {} {};
  use s.above; use next_apart ix c hi {} {}; qed }

// Two threads must not write in the same byte: [n] elements of type [a] use a whole number
// of bytes. The compiler chooses their size: 1, 2 or 4 bits, or a number of bytes.
type aligned⟨a,n:τ⟩ =
  [ Any of (n % 8u64 =? 0u64) ≡ true ; U64 of a ⊂ uint64 ; U32 of a ⊂ uint32
  ; U16 of a ⊂ uint16 ; U8 of a ⊂ uint8 ; F64 of a ⊂ float64 ; F32 of a ⊂ float32 ]
val aligned_u64 : ∀n:τ, aligned⟨uint64,n⟩ = U64[fun x { x }]
val aligned_f64 : ∀n:τ, aligned⟨float64,n⟩ = F64[fun x { x }]
val aligned_f32 : ∀n:τ, aligned⟨float32,n⟩ = F32[fun x { x }]

val left_bounds : ∀i a, ∀ix∈indexes⟨i⟩, ∀lo c m hi∈i, ∀t∈between_part⟨i,a,lo,hi⟩, cuts⟨ix,lo,c,m,hi⟩ ⇒
    has_bounds⟨primitive part_left t m,lo,c⟩ = fun ix lo c m hi t q {
  let i such that ix : indexes⟨i⟩; let u = primitive part_left t m;
  let g : (∀k∈i, inside u k ≡ (ix.leq lo k && ix.leq k c)) = fun k {
    use ix.inside_left t m k; use ix.bounds t k;
    if ix.leq k c {
      if ix.leq m k { use index_trans ix m k c {} {}; ✂ } else {
        use index_total ix m k {}; use index_trans ix k m hi {} {}; if ix.leq lo k { qed } else { qed } }
    } else {
      if ix.leq m k { if ix.leq lo k { if ix.leq k hi { qed } else { qed } } else { qed } } else {
        use index_total ix m c {}; use index_total ix k c {}; use index_total ix m k {};
        use index_next_leq ix c k {}; ✂ } } };
  find_bounds ix lo c u g {} }

val right_bounds : ∀i a, ∀ix∈indexes⟨i⟩, ∀lo c m hi∈i, ∀t∈between_part⟨i,a,lo,hi⟩, cuts⟨ix,lo,c,m,hi⟩ ⇒
    has_bounds⟨primitive part_right t m,m,hi⟩ = fun ix lo c m hi t q {
  let i such that ix : indexes⟨i⟩; let u = primitive part_right t m;
  let g : (∀k∈i, inside u k ≡ (ix.leq m k && ix.leq k hi)) = fun k {
    use ix.inside_right t m k; use ix.bounds t k;
    if ix.leq m k {
      use index_total ix m c {}; use index_trans ix lo c m {} {}; use index_trans ix lo m k {} {};
      if ix.leq k hi { qed } else { qed }
    } else { if ix.leq lo k { if ix.leq k hi { qed } else { qed } } else { qed } } };
  find_bounds ix m hi u g {} }

// The compiler only knows that they have no common element if they are given by the same
// variables [t] and [m].
val part_left : ∀i a, ∀ix∈indexes⟨i⟩, ∀lo c m hi∈i, ∀t∈between_part⟨i,a,lo,hi⟩, cuts⟨ix,lo,c,m,hi⟩ ⇒
    aligned⟨a,ix.dist lo m⟩ ⇒ between_part⟨i,a,lo,c⟩ = fun ix lo c m hi t q h {
  use left_bounds ix lo c m hi t q; primitive part_left t m }
val part_right : ∀i a, ∀ix∈indexes⟨i⟩, ∀lo c m hi∈i, ∀t∈between_part⟨i,a,lo,hi⟩, cuts⟨ix,lo,c,m,hi⟩ ⇒
    aligned⟨a,ix.dist lo m⟩ ⇒ between_part⟨i,a,m,hi⟩ = fun ix lo c m hi t q h {
  use right_bounds ix lo c m hi t q; primitive part_right t m }

// The elements of [u] are the ones of [t] for the same indexes.
type same⟨i,u:τ,t:τ⟩ = ∀k∈index⟨i,u⟩, array_get u k ≡ array_get t k
val get_left : ∀i a, ∀t∈part⟨i,a⟩, ∀m∈i, same⟨i,primitive part_left t m,t⟩ = fun t m k { axiom }
val get_right : ∀i a, ∀t∈part⟨i,a⟩, ∀m∈i, same⟨i,primitive part_right t m,t⟩ = fun t m k { axiom }

//// Join ////////////////////////////////////////////////////////////////////

val join_bounds : ∀i a, ∀lo m hi∈i, ∀t∈part⟨i,a⟩, ∀u∈between_part⟨i,a,m,hi⟩,
    array_min t ≡ lo ⇒ primitive part_meets t u ⇒ has_bounds⟨primitive part_join t u lo m hi,lo,hi⟩ =
  fun lo m hi t u h1 h2 { axiom }
val get_join_left : ∀i a, ∀lo m hi∈i, ∀t u∈part⟨i,a⟩, primitive part_meets t u ⇒
    ∀k∈index⟨i,t⟩, array_get (primitive part_join t u lo m hi) k ≡ array_get t k =
  fun lo m hi t u h k { axiom }
val get_join_right : ∀i a, ∀lo m hi∈i, ∀t u∈part⟨i,a⟩, primitive part_meets t u ⇒
    ∀k∈index⟨i,u⟩, array_get (primitive part_join t u lo m hi) k ≡ array_get u k =
  fun lo m hi t u h k { axiom }

val cut_meets : ∀i a, ∀ix∈indexes⟨i⟩, ∀lo c m hi∈i, ∀t∈between_part⟨i,a,lo,c⟩, ∀u∈between_part⟨i,a,m,hi⟩,
    cuts⟨ix,lo,c,m,hi⟩ ⇒ primitive part_meets t u =
  fun ix lo c m hi t u q { use ix.meets t u {} {}; qed }

// Nothing is copied if they are in the same array.
val part_join : ∀i a, ∀ix∈indexes⟨i⟩, ∀lo c m hi∈i, between_part⟨i,a,lo,c⟩ ⇒ between_part⟨i,a,m,hi⟩ ⇒
    cuts⟨ix,lo,c,m,hi⟩ ⇒ between_part⟨i,a,lo,hi⟩ = fun ix lo c m hi t u q {
  use cut_meets ix lo c m hi t u q; use join_bounds lo m hi t u {} {};
  primitive part_join t u lo m hi }

//// The array with the elements of a part ///////////////////////////////////

val bounds_array : ∀i a, ∀lo hi∈i, ∀t∈between_part⟨i,a,lo,hi⟩,
    has_bounds⟨primitive part_array t lo hi,lo,hi⟩ = fun lo hi t { axiom }
val get_array : ∀i a, ∀lo hi∈i, ∀t∈between_part⟨i,a,lo,hi⟩, same⟨i,primitive part_array t lo hi,t⟩ =
  fun lo hi t k { axiom }

type between_array⟨i,a,lo:τ,hi:τ⟩ = ∃t, t∈((array⟨i,a⟩ | array_min t ≡ lo) | array_max t ≡ hi)
// Nothing is copied if the part is a whole array.
val part_array : ∀i a, ∀lo hi∈i, between_part⟨i,a,lo,hi⟩ ⇒ between_array⟨i,a,lo,hi⟩ = fun lo hi t {
  use bounds_array lo hi t; primitive part_array t lo hi }

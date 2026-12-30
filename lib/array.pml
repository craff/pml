// Arrays: the indexes are the machine integers of type [i] between two bounds. There is no
// array if [i] is not a type of machine integers.
include lib.bool
include lib.nat
include lib.uint64

type array⟨i:ο,a:ο⟩ = primitive⟨array, i, a⟩
// A part of an array, which has less operations: see lib/array_part.pml. An array is a part.
type part⟨i:ο,a:ο⟩ = primitive⟨part, i, a⟩

// An empty array has the bounds 1 and 0.
val array_min : ∀i a, array⟨i,a⟩ ⇒ i = primitive array_min
val array_max : ∀i a, array⟨i,a⟩ ⇒ i = primitive array_max

type has_bounds⟨t:τ,lo:τ,hi:τ⟩ = ({} | array_min t ≡ lo) | array_max t ≡ hi

// Is there an element with this index ?
val inside : ∀i a, array⟨i,a⟩ ⇒ i ⇒ bool = primitive array_in

type index⟨i,t⟩ = ∃k, k∈(i | inside t k)

val array_get : ∀i a, ∀t∈part⟨i,a⟩, index⟨i,t⟩ ⇒ a = primitive array_get
val array_set : ∀i a, ∀t∈array⟨i,a⟩, index⟨i,t⟩ ⇒ a ⇒ array⟨i,a⟩ = primitive array_set
// The same as [array_set], but in place: the compiler refuses the program if the old
// array may be read after.
val array_update : ∀i a, ∀t∈array⟨i,a⟩, index⟨i,t⟩ ⇒ a ⇒ array⟨i,a⟩ =
  fun t k x { update t { primitive array_set t k x } }
val array_map : ∀i a b, (a ⇒ b) ⇒ array⟨i,a⟩ ⇒ array⟨i,b⟩ = primitive array_map

// The creation depends on the type of the indexes: here they have the type uint64, and
// lib/index.pml has the other ones. The first arguments are the bounds.
type between⟨lo,hi⟩ = ∃i, i∈((uint64 | lo ≤ i) | i ≤ hi)

val array_make : ∀a, uint64 ⇒ uint64 ⇒ a ⇒ array⟨uint64,a⟩ = primitive uint64_array_make
val array_init : ∀a, ∀lo hi∈uint64, (between⟨lo,hi⟩ ⇒ a) ⇒ array⟨uint64,a⟩ =
  primitive uint64_array_init

//// Laws for all the types of indexes ///////////////////////////////////////

val inside_set : ∀i a, ∀t∈part⟨i,a⟩, ∀k∈index⟨i,t⟩, ∀x∈a, ∀l∈i,
    inside (array_set t k x) l ≡ inside t l = fun t k x l { axiom }
val get_set_same : ∀i a, ∀t∈part⟨i,a⟩, ∀k∈index⟨i,t⟩, ∀x∈a,
    array_get (array_set t k x) k ≡ x = fun t k x { axiom }
val get_set_other : ∀i a, ∀t∈part⟨i,a⟩, ∀k∈index⟨i,t⟩, ∀x∈a, ∀l∈index⟨i,t⟩,
    (k ≡ l ⇒ ∀b, b) ⇒ array_get (array_set t k x) l ≡ array_get t l =
  fun t k x l h { axiom }

val min_set : ∀i a, ∀t∈part⟨i,a⟩, ∀k∈index⟨i,t⟩, ∀x∈a,
    array_min (array_set t k x) ≡ array_min t = fun t k x { axiom }
val max_set : ∀i a, ∀t∈part⟨i,a⟩, ∀k∈index⟨i,t⟩, ∀x∈a,
    array_max (array_set t k x) ≡ array_max t = fun t k x { axiom }

// The bounds of a part are only known by the proofs of equalities, not by the programs.
val part_bounds : ∀i a, ∀t∈part⟨i,a⟩, ∀x y:τ,
    (∀m l∈i, array_min t ≡ m ⇒ array_max t ≡ l ⇒ x ≡ y) ⇒ x ≡ y = fun t f { axiom }

val inside_map : ∀i a b, ∀f∈(a ⇒ b), ∀t∈array⟨i,a⟩, ∀k∈i,
    inside (array_map f t) k ≡ inside t k = fun f t k { axiom }
val get_map : ∀i a b, ∀f∈(a ⇒ b), ∀t∈array⟨i,a⟩, ∀k∈index⟨i,t⟩,
    array_get (array_map f t) k ≡ f (array_get t k) = fun f t k { axiom }

// Two arrays with the same bounds and the same elements are equal.
val array_ext : ∀i a, ∀t u∈array⟨i,a⟩,
    array_min t ≡ array_min u ⇒ array_max t ≡ array_max u ⇒
    (∀k∈index⟨i,t⟩, array_get t k ≡ array_get u k) ⇒ t ≡ u = fun t u h1 h2 h { axiom }

//// Laws for uint64 /////////////////////////////////////////////////////////

val inside_law : ∀a, ∀t∈part⟨uint64,a⟩, ∀i∈uint64,
    inside t i ≡ (array_min t ≤ i && i ≤ array_max t) = fun t i { axiom }

val inside_make : ∀a, ∀lo hi∈uint64, ∀x∈a, ∀i∈uint64,
    inside (array_make lo hi x) i ≡ (lo ≤ i && i ≤ hi) = fun lo hi x i { axiom }
val get_make : ∀a, ∀lo hi∈uint64, ∀x∈a, ∀i∈between⟨lo,hi⟩,
    array_get (array_make lo hi x) i ≡ x = fun lo hi x i { axiom }

val inside_init : ∀a, ∀lo hi∈uint64, ∀f∈(between⟨lo,hi⟩ ⇒ a), ∀i∈uint64,
    inside (array_init lo hi f) i ≡ (lo ≤ i && i ≤ hi) = fun lo hi f i { axiom }
val get_init : ∀a, ∀lo hi∈uint64, ∀f∈(between⟨lo,hi⟩ ⇒ a), ∀i∈between⟨lo,hi⟩,
    array_get (array_init lo hi f) i ≡ f i = fun lo hi f i { axiom }

val min_init : ∀a, ∀lo hi∈uint64, ∀f∈(between⟨lo,hi⟩ ⇒ a), lo ≤ hi ⇒
    array_min (array_init lo hi f) ≡ lo = fun lo hi f h { axiom }
val max_init : ∀a, ∀lo hi∈uint64, ∀f∈(between⟨lo,hi⟩ ⇒ a), lo ≤ hi ⇒
    array_max (array_init lo hi f) ≡ hi = fun lo hi f h { axiom }

//// Arrays that are filled after their creation ////////////////////////////

// The elements of a new array are not known. The first argument only gives their
// representation in memory: it should be the one of the elements that will be written.
type any = ∃b, b
val array_new : ∀a, array⟨uint64,a⟩ ⇒ uint64 ⇒ uint64 ⇒ array⟨uint64,any⟩ =
  primitive uint64_array_new

val inside_new : ∀a, ∀t∈array⟨uint64,a⟩, ∀lo hi∈uint64, ∀i∈uint64,
    inside (array_new t lo hi) i ≡ (lo ≤ i && i ≤ hi) = fun t lo hi i { axiom }
val min_new : ∀a, ∀t∈array⟨uint64,a⟩, ∀lo hi∈uint64, lo ≤ hi ⇒
    array_min (array_new t lo hi) ≡ lo = fun t lo hi h { axiom }
val max_new : ∀a, ∀t∈array⟨uint64,a⟩, ∀lo hi∈uint64, lo ≤ hi ⇒
    array_max (array_new t lo hi) ≡ hi = fun t lo hi h { axiom }

// If all the elements have the type [a], the array is an array of [a]: it is equal to an
// array that is built by [array_init]. Nothing is computed.
type filled⟨a,t⟩ = ∀k∈index⟨uint64,t⟩, ∃x, x∈(a | x ≡ array_get t k)

val eq_init : ∀a, ∀t∈array⟨uint64,any⟩, ∀lo hi∈uint64, ∀f∈(between⟨lo,hi⟩ ⇒ a),
    lo ≡ array_min t ⇒ hi ≡ array_max t ⇒ lo ≤ hi ⇒
    (∀k∈between⟨lo,hi⟩, f k ≡ array_get t k) ⇒ t ≡ array_init lo hi f =
  fun t lo hi f e1 e2 e3 e {
    let u = array_init lo hi f;
    use min_init lo hi f {}; use max_init lo hi f {};
    let g : (∀k∈index⟨uint64,t⟩, array_get t k ≡ array_get u k) = fun k {
      use inside_law t k; use get_init lo hi f k; use e k; qed };
    use array_ext t u {} {} g; qed
  }
val array_filled : ∀a, ∀t∈array⟨uint64,any⟩, array_min t ≤ array_max t ⇒
    filled⟨a,t⟩ ⇒ array⟨uint64,a⟩ =
  fun t ne h {
    let a such that h : filled⟨a,t⟩;
    let lo = array_min t; let hi = array_max t;
    let f : (between⟨lo,hi⟩ ⇒ a) = fun k { use inside_law t k; h k };
    check { array_init lo hi f } for { t } because {
      let g : (∀k∈between⟨lo,hi⟩, f k ≡ array_get t k) = fun k {
        use inside_law t k; let x = h k; qed };
      use eq_init t lo hi f {} {} {} g; qed }
  }

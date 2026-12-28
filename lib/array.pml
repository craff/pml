// Arrays: the indexes are the machine integers of type [i] between two bounds. There is no
// array if [i] is not a type of machine integers.
include lib.bool
include lib.nat
include lib.uint64

type array⟨i:ο,a:ο⟩ = primitive⟨array, i, a⟩

// An empty array has the bounds 1 and 0.
val array_min : ∀i a, array⟨i,a⟩ ⇒ i = primitive array_min
val array_max : ∀i a, array⟨i,a⟩ ⇒ i = primitive array_max

// Is there an element with this index ?
val inside : ∀i a, array⟨i,a⟩ ⇒ i ⇒ bool = primitive array_in

type index⟨i,t⟩ = ∃k, k∈(i | inside t k)

val array_get : ∀i a, ∀t∈array⟨i,a⟩, index⟨i,t⟩ ⇒ a = primitive array_get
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

val inside_set : ∀i a, ∀t∈array⟨i,a⟩, ∀k∈index⟨i,t⟩, ∀x∈a, ∀l∈i,
    inside (array_set t k x) l ≡ inside t l = fun t k x l { axiom }
val get_set_same : ∀i a, ∀t∈array⟨i,a⟩, ∀k∈index⟨i,t⟩, ∀x∈a,
    array_get (array_set t k x) k ≡ x = fun t k x { axiom }
val get_set_other : ∀i a, ∀t∈array⟨i,a⟩, ∀k∈index⟨i,t⟩, ∀x∈a, ∀l∈index⟨i,t⟩,
    (k ≡ l ⇒ ∀b, b) ⇒ array_get (array_set t k x) l ≡ array_get t l =
  fun t k x l h { axiom }

val inside_map : ∀i a b, ∀f∈(a ⇒ b), ∀t∈array⟨i,a⟩, ∀k∈i,
    inside (array_map f t) k ≡ inside t k = fun f t k { axiom }
val get_map : ∀i a b, ∀f∈(a ⇒ b), ∀t∈array⟨i,a⟩, ∀k∈index⟨i,t⟩,
    array_get (array_map f t) k ≡ f (array_get t k) = fun f t k { axiom }

// Two arrays with the same bounds and the same elements are equal.
val array_ext : ∀i a, ∀t u∈array⟨i,a⟩,
    array_min t ≡ array_min u ⇒ array_max t ≡ array_max u ⇒
    (∀k∈index⟨i,t⟩, array_get t k ≡ array_get u k) ⇒ t ≡ u = fun t u h1 h2 h { axiom }

//// Laws for uint64 /////////////////////////////////////////////////////////

val inside_law : ∀a, ∀t∈array⟨uint64,a⟩, ∀i∈uint64,
    inside t i ≡ (array_min t ≤ i && i ≤ array_max t) = fun t i { axiom }

val inside_make : ∀a, ∀lo hi∈uint64, ∀x∈a, ∀i∈uint64,
    inside (array_make lo hi x) i ≡ (lo ≤ i && i ≤ hi) = fun lo hi x i { axiom }
val get_make : ∀a, ∀lo hi∈uint64, ∀x∈a, ∀i∈between⟨lo,hi⟩,
    array_get (array_make lo hi x) i ≡ x = fun lo hi x i { axiom }

val inside_init : ∀a, ∀lo hi∈uint64, ∀f∈(between⟨lo,hi⟩ ⇒ a), ∀i∈uint64,
    inside (array_init lo hi f) i ≡ (lo ≤ i && i ≤ hi) = fun lo hi f i { axiom }
val get_init : ∀a, ∀lo hi∈uint64, ∀f∈(between⟨lo,hi⟩ ⇒ a), ∀i∈between⟨lo,hi⟩,
    array_get (array_init lo hi f) i ≡ f i = fun lo hi f i { axiom }

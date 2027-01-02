// Arrays: the indexes are the machine integers between two bounds, here of type uint64.
// The other types of indexes have the same primitives, for instance int32_array_get.
include lib.bool
include lib.nat
include lib.uint64

type array⟨a:ο⟩ = primitive⟨uint64_array, a⟩

val array_min : ∀a, array⟨a⟩ ⇒ uint64 = primitive uint64_array_min
val array_max : ∀a, array⟨a⟩ ⇒ uint64 = primitive uint64_array_max

// Is there an element with this index ?
val inside : ∀a, array⟨a⟩ ⇒ uint64 ⇒ bool = primitive uint64_array_in

type index⟨t⟩ = ∃i, i∈(uint64 | inside t i)
type between⟨lo,hi⟩ = ∃i, i∈((uint64 | lo ≤ i) | i ≤ hi)

// The first arguments are the bounds. An empty array has the bounds 1 and 0.
val array_make : ∀a, uint64 ⇒ uint64 ⇒ a ⇒ array⟨a⟩ = primitive uint64_array_make
val array_init : ∀a, ∀lo hi∈uint64, (between⟨lo,hi⟩ ⇒ a) ⇒ array⟨a⟩ =
  primitive uint64_array_init

val array_get : ∀a, ∀t∈array⟨a⟩, index⟨t⟩ ⇒ a = primitive uint64_array_get
val array_set : ∀a, ∀t∈array⟨a⟩, index⟨t⟩ ⇒ a ⇒ array⟨a⟩ = primitive uint64_array_set
val array_map : ∀a b, (a ⇒ b) ⇒ array⟨a⟩ ⇒ array⟨b⟩ = primitive uint64_array_map

//// Laws ////////////////////////////////////////////////////////////////////

val inside_law : ∀a, ∀t∈array⟨a⟩, ∀i∈uint64,
    inside t i ≡ (array_min t ≤ i && i ≤ array_max t) = fun t i { axiom }

val inside_make : ∀a, ∀lo hi∈uint64, ∀x∈a, ∀i∈uint64,
    inside (array_make lo hi x) i ≡ (lo ≤ i && i ≤ hi) = fun lo hi x i { axiom }
val get_make : ∀a, ∀lo hi∈uint64, ∀x∈a, ∀i∈between⟨lo,hi⟩,
    array_get (array_make lo hi x) i ≡ x = fun lo hi x i { axiom }

val inside_init : ∀a, ∀lo hi∈uint64, ∀f∈(between⟨lo,hi⟩ ⇒ a), ∀i∈uint64,
    inside (array_init lo hi f) i ≡ (lo ≤ i && i ≤ hi) = fun lo hi f i { axiom }
val get_init : ∀a, ∀lo hi∈uint64, ∀f∈(between⟨lo,hi⟩ ⇒ a), ∀i∈between⟨lo,hi⟩,
    array_get (array_init lo hi f) i ≡ f i = fun lo hi f i { axiom }

val inside_set : ∀a, ∀t∈array⟨a⟩, ∀i∈index⟨t⟩, ∀x∈a, ∀j∈uint64,
    inside (array_set t i x) j ≡ inside t j = fun t i x j { axiom }
val get_set_same : ∀a, ∀t∈array⟨a⟩, ∀i∈index⟨t⟩, ∀x∈a,
    array_get (array_set t i x) i ≡ x = fun t i x { axiom }
val get_set_other : ∀a, ∀t∈array⟨a⟩, ∀i∈index⟨t⟩, ∀x∈a, ∀j∈index⟨t⟩,
    (i =? j) ≡ false ⇒ array_get (array_set t i x) j ≡ array_get t j =
  fun t i x j h { axiom }

val inside_map : ∀a b, ∀f∈(a ⇒ b), ∀t∈array⟨a⟩, ∀i∈uint64,
    inside (array_map f t) i ≡ inside t i = fun f t i { axiom }
val get_map : ∀a b, ∀f∈(a ⇒ b), ∀t∈array⟨a⟩, ∀i∈index⟨t⟩,
    array_get (array_map f t) i ≡ f (array_get t i) = fun f t i { axiom }

// Two arrays with the same bounds and the same elements are equal.
val array_ext : ∀a, ∀t u∈array⟨a⟩,
    array_min t ≡ array_min u ⇒ array_max t ≡ array_max u ⇒
    (∀i∈index⟨t⟩, array_get t i ≡ array_get u i) ⇒ t ≡ u = fun t u h1 h2 h { axiom }

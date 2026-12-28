// Parts of an array. They are ordinary arrays, with the same indexes: only the program
// knows that they are in the same block.
include lib.bool
include lib.uint64
include lib.array

// The elements with an index smaller than [m], and the other ones. Nothing is copied, and
// [array_update] may be used on a part if the elements of this part are not read after. The
// two parts must be given by the same variables [t] and [m], otherwise the compiler does not
// know that they have no common element.
val array_left : ∀a, array⟨uint64,a⟩ ⇒ uint64 ⇒ array⟨uint64,a⟩ = primitive uint64_array_left
val array_right : ∀a, array⟨uint64,a⟩ ⇒ uint64 ⇒ array⟨uint64,a⟩ = primitive uint64_array_right

// The elements of [t], and then the ones of [u] with the next indexes. Nothing is copied if
// the arrays are two parts of the same one, next to each other.
val array_join : ∀i a, array⟨i,a⟩ ⇒ array⟨i,a⟩ ⇒ array⟨i,a⟩ = primitive array_join

//// Laws ////////////////////////////////////////////////////////////////////

val inside_left : ∀a, ∀t∈array⟨uint64,a⟩, ∀m k∈uint64,
    inside (array_left t m) k ≡ (inside t k && k < m) = fun t m k { axiom }
val inside_right : ∀a, ∀t∈array⟨uint64,a⟩, ∀m k∈uint64,
    inside (array_right t m) k ≡ (inside t k && m ≤ k) = fun t m k { axiom }
val get_left : ∀a, ∀t∈array⟨uint64,a⟩, ∀m∈uint64, ∀k∈index⟨uint64,t⟩, k < m ⇒
    array_get (array_left t m) k ≡ array_get t k = fun t m k h { axiom }
val get_right : ∀a, ∀t∈array⟨uint64,a⟩, ∀m∈uint64, ∀k∈index⟨uint64,t⟩, m ≤ k ⇒
    array_get (array_right t m) k ≡ array_get t k = fun t m k h { axiom }

type cuts⟨t:τ,m:τ⟩ = (array_min t < m && m ≤ array_max t) ≡ true
val min_left : ∀a, ∀t∈array⟨uint64,a⟩, ∀m∈uint64, cuts⟨t,m⟩ ⇒
    array_min (array_left t m) ≡ array_min t = fun t m h { axiom }
val max_left : ∀a, ∀t∈array⟨uint64,a⟩, ∀m∈uint64, cuts⟨t,m⟩ ⇒
    array_max (array_left t m) ≡ m - 1u64 = fun t m h { axiom }
val min_right : ∀a, ∀t∈array⟨uint64,a⟩, ∀m∈uint64, cuts⟨t,m⟩ ⇒
    array_min (array_right t m) ≡ m = fun t m h { axiom }
val max_right : ∀a, ∀t∈array⟨uint64,a⟩, ∀m∈uint64, cuts⟨t,m⟩ ⇒
    array_max (array_right t m) ≡ array_max t = fun t m h { axiom }

val join_split : ∀a, ∀t∈array⟨uint64,a⟩, ∀m∈uint64,
    array_join (array_left t m) (array_right t m) ≡ t = fun t m { axiom }

// Two arrays that are not empty, next to each other.
type adjacent⟨t:τ,u:τ⟩ = ((array_min t ≤ array_max t && array_min u ≤ array_max u) &&
    (array_max t < array_min u && array_max t + 1u64 =? array_min u)) ≡ true
val inside_join : ∀a, ∀t u∈array⟨uint64,a⟩, adjacent⟨t,u⟩ ⇒ ∀k∈uint64,
    inside (array_join t u) k ≡ (inside t k || inside u k) = fun t u h k { axiom }
val get_join_left : ∀a, ∀t u∈array⟨uint64,a⟩, adjacent⟨t,u⟩ ⇒ ∀k∈index⟨uint64,t⟩,
    array_get (array_join t u) k ≡ array_get t k = fun t u h k { axiom }
val get_join_right : ∀a, ∀t u∈array⟨uint64,a⟩, adjacent⟨t,u⟩ ⇒ ∀k∈index⟨uint64,u⟩,
    array_get (array_join t u) k ≡ array_get u k = fun t u h k { axiom }
val min_join : ∀a, ∀t u∈array⟨uint64,a⟩, adjacent⟨t,u⟩ ⇒
    array_min (array_join t u) ≡ array_min t = fun t u h { axiom }
val max_join : ∀a, ∀t u∈array⟨uint64,a⟩, adjacent⟨t,u⟩ ⇒
    array_max (array_join t u) ≡ array_max u = fun t u h { axiom }

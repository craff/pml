// Parts of arrays. A part is the same block as the whole array: nothing is copied, and its
// bounds do not exist at execution. The proofs use [array_min], [array_max] and [inside] to
// be sure that a program only uses its part, but a program can not compute them.
include lib.bool
include lib.uint64
include lib.uint8
include lib.uint16
include lib.uint32
include lib.float64
include lib.float32
include lib.array

val part_get : ∀a, ∀t∈part⟨a⟩, index⟨uint64,t⟩ ⇒ a = primitive part_get
val part_set : ∀a, ∀t∈part⟨a⟩, index⟨uint64,t⟩ ⇒ a ⇒ part⟨a⟩ = primitive part_set
// The update is always in place, and two threads may update the two parts of an array.
val part_update : ∀a, ∀t∈part⟨a⟩, index⟨uint64,t⟩ ⇒ a ⇒ part⟨a⟩ =
  fun t k x { update t (primitive part_set t k x) }

// Two threads must not write in the same byte: [n] elements of type [a] use a whole number
// of bytes. The compiler chooses their size: 1, 2 or 4 bits, or a number of bytes.
type aligned⟨a,n:τ⟩ =
  [ Any of (n % 8u64 =? 0u64) ≡ true ; U64 of a ⊂ uint64 ; U32 of a ⊂ uint32
  ; U16 of a ⊂ uint16 ; U8 of a ⊂ uint8 ; F64 of a ⊂ float64 ; F32 of a ⊂ float32 ]
val aligned_u64 : ∀n:τ, aligned⟨uint64,n⟩ = U64[fun x { x }]
val aligned_f64 : ∀n:τ, aligned⟨float64,n⟩ = F64[fun x { x }]
val aligned_f32 : ∀n:τ, aligned⟨float32,n⟩ = F32[fun x { x }]

// The elements with an index smaller than [m], and the other ones. The compiler only knows
// that they have no common element if they are given by the same variables [t] and [m].
val part_left : ∀a, ∀t∈part⟨a⟩, ∀m∈uint64, aligned⟨a,m - array_min t⟩ ⇒ part⟨a⟩ =
  fun t m h { primitive uint64_part_left t m }
val part_right : ∀a, ∀t∈part⟨a⟩, ∀m∈uint64, aligned⟨a,m - array_min t⟩ ⇒ part⟨a⟩ =
  fun t m h { primitive uint64_part_right t m }

// The bounds of a part, for the proofs.
type bounds⟨t:τ,lo:τ,hi:τ⟩ = ({} | array_min t ≡ lo) | array_max t ≡ hi

// Two parts next to each other: [t] is before the index [m], and [u] starts there. Nothing is
// copied if they are in the same array.
val part_join : ∀a, ∀t u∈part⟨a⟩, ∀lo m hi∈uint64, bounds⟨t,lo,m - 1u64⟩ ⇒ bounds⟨u,m,hi⟩ ⇒
    lo ≤ m ⇒ part⟨a⟩ =
  fun t u lo m hi h1 h2 h3 { primitive uint64_part_join t u lo m hi }

// The array with the elements of a part. Nothing is copied if the part is a whole array.
val part_array : ∀a, ∀t∈part⟨a⟩, ∀lo hi∈uint64, bounds⟨t,lo,hi⟩ ⇒ array⟨uint64,a⟩ =
  fun t lo hi h { primitive part_array t lo hi }

//// Laws ////////////////////////////////////////////////////////////////////

val get_part : ∀a, ∀t∈part⟨a⟩, ∀k∈index⟨uint64,t⟩, part_get t k ≡ array_get t k =
  fun t k { axiom }

val inside_part : ∀a, ∀t∈part⟨a⟩, ∀k∈index⟨uint64,t⟩, ∀x∈a, ∀l∈uint64,
    inside (part_set t k x) l ≡ inside t l = fun t k x l { axiom }
val part_same : ∀a, ∀t∈part⟨a⟩, ∀k∈index⟨uint64,t⟩, ∀x∈a,
    array_get (part_set t k x) k ≡ x = fun t k x { axiom }
val part_other : ∀a, ∀t∈part⟨a⟩, ∀k∈index⟨uint64,t⟩, ∀x∈a, ∀l∈index⟨uint64,t⟩,
    (k ≡ l ⇒ ∀b, b) ⇒ array_get (part_set t k x) l ≡ array_get t l =
  fun t k x l h { axiom }
val min_part : ∀a, ∀t∈part⟨a⟩, ∀k∈index⟨uint64,t⟩, ∀x∈a,
    array_min (part_set t k x) ≡ array_min t = fun t k x { axiom }
val max_part : ∀a, ∀t∈part⟨a⟩, ∀k∈index⟨uint64,t⟩, ∀x∈a,
    array_max (part_set t k x) ≡ array_max t = fun t k x { axiom }

val inside_left : ∀a, ∀t∈part⟨a⟩, ∀m∈uint64, ∀h∈aligned⟨a,m - array_min t⟩, ∀k∈uint64,
    inside (part_left t m h) k ≡ (inside t k && k < m) = fun t m h k { axiom }
val inside_right : ∀a, ∀t∈part⟨a⟩, ∀m∈uint64, ∀h∈aligned⟨a,m - array_min t⟩, ∀k∈uint64,
    inside (part_right t m h) k ≡ (inside t k && m ≤ k) = fun t m h k { axiom }
val get_left : ∀a, ∀t∈part⟨a⟩, ∀m∈uint64, ∀h∈aligned⟨a,m - array_min t⟩,
    ∀k∈index⟨uint64,t⟩, k < m ⇒ array_get (part_left t m h) k ≡ array_get t k =
  fun t m h k e { axiom }
val get_right : ∀a, ∀t∈part⟨a⟩, ∀m∈uint64, ∀h∈aligned⟨a,m - array_min t⟩,
    ∀k∈index⟨uint64,t⟩, m ≤ k ⇒ array_get (part_right t m h) k ≡ array_get t k =
  fun t m h k e { axiom }

type cuts⟨lo:τ,m:τ,hi:τ⟩ = (lo < m && m ≤ hi) ≡ true
val bounds_left : ∀a, ∀t∈part⟨a⟩, ∀lo hi∈uint64, bounds⟨t,lo,hi⟩ ⇒ ∀m∈uint64, cuts⟨lo,m,hi⟩ ⇒
    ∀h∈aligned⟨a,m - array_min t⟩, bounds⟨part_left t m h,lo,m - 1u64⟩ =
  fun t lo hi b m c h { axiom }
val bounds_right : ∀a, ∀t∈part⟨a⟩, ∀lo hi∈uint64, bounds⟨t,lo,hi⟩ ⇒ ∀m∈uint64, cuts⟨lo,m,hi⟩ ⇒
    ∀h∈aligned⟨a,m - array_min t⟩, bounds⟨part_right t m h,m,hi⟩ =
  fun t lo hi b m c h { axiom }

// A part with these bounds.
type between_part⟨a,lo:τ,hi:τ⟩ = ∃t, t∈((part⟨a⟩ | array_min t ≡ lo) | array_max t ≡ hi)
val inside_bounds : ∀a, ∀lo hi∈uint64, ∀t∈between_part⟨a,lo,hi⟩, ∀k∈uint64,
    lo ≤ k ⇒ k ≤ hi ⇒ inside t k = fun lo hi t k h1 h2 { use inside_law t k; qed }

val bounds_join : ∀a, ∀t u∈part⟨a⟩, ∀lo m hi∈uint64, ∀h1∈bounds⟨t,lo,m - 1u64⟩,
    ∀h2∈bounds⟨u,m,hi⟩, ∀h3∈(lo ≤ m), cuts⟨lo,m,hi⟩ ⇒
    bounds⟨part_join t u lo m hi h1 h2 h3,lo,hi⟩ = fun t u lo m hi h1 h2 h3 c { axiom }
val get_join_left : ∀a, ∀t u∈part⟨a⟩, ∀lo m hi∈uint64, ∀h1∈bounds⟨t,lo,m - 1u64⟩,
    ∀h2∈bounds⟨u,m,hi⟩, ∀h3∈(lo ≤ m), ∀k∈index⟨uint64,t⟩,
    array_get (part_join t u lo m hi h1 h2 h3) k ≡ array_get t k =
  fun t u lo m hi h1 h2 h3 k { axiom }
val get_join_right : ∀a, ∀t u∈part⟨a⟩, ∀lo m hi∈uint64, ∀h1∈bounds⟨t,lo,m - 1u64⟩,
    ∀h2∈bounds⟨u,m,hi⟩, ∀h3∈(lo ≤ m), ∀k∈index⟨uint64,u⟩,
    array_get (part_join t u lo m hi h1 h2 h3) k ≡ array_get u k =
  fun t u lo m hi h1 h2 h3 k { axiom }

val bounds_array : ∀a, ∀t∈part⟨a⟩, ∀lo hi∈uint64, ∀h∈bounds⟨t,lo,hi⟩,
    bounds⟨part_array t lo hi h,lo,hi⟩ = fun t lo hi h { axiom }
val get_array : ∀a, ∀t∈part⟨a⟩, ∀lo hi∈uint64, ∀h∈bounds⟨t,lo,hi⟩, ∀k∈index⟨uint64,t⟩,
    array_get (part_array t lo hi h) k ≡ array_get t k = fun t lo hi h k { axiom }

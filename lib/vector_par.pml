// Creation of a vector with at most 2^[tasks] tasks. A task has at least 8 elements, and the first element is computed twice.
include lib.bool
include lib.nat
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.array
include lib.index
include lib.array_part
include lib.array_par_merge
include lib.array_par_init
include lib.array_fill
include lib.vector

val par_init : nat ⇒ ∀a, ∀n∈uint64, ∀f∈(upto⟨n⟩ ⇒ a), ∃t, t∈(vector⟨a,n⟩ | t ≡ vector_init n f) = fun tasks n f {
  let a such that f : (upto⟨n⟩ ⇒ a); use zero_leq64 n; use min_init 0u64 n f {}; use max_init 0u64 n f {};
  let g : values⟨uint64,a,index_u64,0u64,n⟩ = f; array_par_init tasks index_u64 0u64 n g }

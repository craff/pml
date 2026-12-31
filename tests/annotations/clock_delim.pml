// ERROR: Arrow clash
// The clock does not give two times the same number: [c 5 ≡ c 5] must not be known.
include lib.nat
val c : nat ⇒ nat = fun x { delim { let n : ∃n:ι, n∈nat | ψ⟨n⟩ ≡ x = χ x; n } }

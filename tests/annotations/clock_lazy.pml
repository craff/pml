// ERROR: Arrow clash
// The number in this suspension is not known: its type is [lazy?⟨nat⟩].
include lib.nat
val number : nat ⇒ lazy⟨nat⟩ = fun x { lazy { let n : ∃n:ι, n∈nat | ψ⟨n⟩ ≡ x = χ x; n } }

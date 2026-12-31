// ERROR: Arrow clash
include lib.nat
val c : nat ⇒ꜝ nat = fun x { let n : ∃n:ι, n∈nat | ψ⟨n⟩ ≡ x = χ x; n }
val h : nat ⇒ {} = fun x { let a = c x; {} }

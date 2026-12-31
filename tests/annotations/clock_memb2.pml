// ERROR: y = c
include lib.nat
val c : nat ⇒ꜝ nat = fun x { let n : ∃n:ι, n∈nat | ψ⟨n⟩ ≡ x = χ x; n }
val h : ∀x:ι, x∈nat ⇒ꜝ (c x)∈nat = fun x { let y = c x; y }

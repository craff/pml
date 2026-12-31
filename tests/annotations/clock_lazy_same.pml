// ERROR: a = b
include lib.nat
val c : nat ⇒ꜝ nat = fun x { let n : ∃n:ι, n∈nat | ψ⟨n⟩ ≡ x = χ x; n }
val main : {} = let l : lazyꜝ⟨nat⟩ = lazy { c 5 }; let a = force l; let b = force l; show a ≡ b; {}

// ERROR: a = b
include lib.nat
val c : nat ⇒ꜝ nat = fun x { let n : ∃n:ι, n∈nat | ψ⟨n⟩ ≡ x = χ x; n }
val g : ∀f∈(nat ⇒ꜝ nat), {} ⇒ꜝ {} = fun f _ { let a = f 5; let b = f 5; show a ≡ b; {} }

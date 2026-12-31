// ERROR: a = b
include lib.nat
val c : nat ⇒? nat = fun x { let n : ∃n:ι, n∈nat | ψ⟨n⟩ ≡ x = χ x; n }
val g : ∀f∈(nat ⇒? nat), {} ⇒? {} = fun f _ { let a = f 5; let b = f 5; show a ≡ b; {} }

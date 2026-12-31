// ERROR: a = b
include lib.nat
val c : nat ⇒? nat = fun x { let n : ∃n:ι, n∈nat | ψ⟨n⟩ ≡ x = χ x; n }
val d : nat ⇒ nat ⇒? nat = fun y x { c x }
val main : {} = let f = d 1; let a = f 5; let b = f 5; show a ≡ b; {}

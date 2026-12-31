// ERROR: a = b
include lib.nat
val c : nat ⇒? nat = fun x { let n : ∃n:ι, n∈nat | ψ⟨n⟩ ≡ x = χ x; n }
val z : {} ⇒? nat = fun _ { c 5 }
val main : {} = let a = z {}; let b = z {}; show a ≡ b; {}

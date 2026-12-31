// ERROR: a = b
include lib.nat
val c : nat ⇒ꜝ nat = fun x { let n : ∃n:ι, n∈nat | ψ⟨n⟩ ≡ x = χ x; n }
val z : {} ⇒ꜝ nat = fun _ { c 5 }
val main : {} = let a = z {}; let b = z {}; show a ≡ b; {}

// ERROR: a = b
// The two numbers are not equal, even if they are given by the same function.
include lib.nat
include lib.nat_proofs
val c : nat ⇒ꜝ nat = fun x { let n : ∃n:ι, n∈nat | ψ⟨n⟩ ≡ x = χ x; n }
val main : {} = let a = c 5; let b = c 5; show a ≡ b; print "same\n"

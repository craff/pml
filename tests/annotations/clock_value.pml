// ERROR: Effect NonDet is not legal here
// The number in the program is not the one in the proofs.
include lib.nat
val five : nat = let n : ∃n:ι, n∈nat | ψ⟨n⟩ ≡ 5 = χ 5; n

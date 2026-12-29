include lib.nat

// The clock gives a new number each time.
val main : {} =
  let a : ∃n, n∈nat | ψ⟨n⟩ ≡ 5 = χ 5;
  let b : ∃n, n∈nat | ψ⟨n⟩ ≡ 7 = χ 7;
  println_nat a; println_nat b

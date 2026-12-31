// A call which reads the clock is not erased, even if its result is not used.
include lib.nat
val number : nat ⇒ꜝ nat = fun x { let n : ∃n, n∈nat | ψ⟨n⟩ ≡ x = χ x; n }
val main : {} = let a = number 5; let b = number 7; println_nat b

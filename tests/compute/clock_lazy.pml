include lib.nat

// Two values must not have the same number, even when it is computed later.
val number : nat ⇒ lazyꜝ⟨nat⟩ = fun x { lazy { let n : ∃n, n∈nat | ψ⟨n⟩ ≡ x = χ x; n } }

val main : {} =
  let a = number 5;
  let b = number 7;
  println_nat (force a); println_nat (force b); println_nat (force a)

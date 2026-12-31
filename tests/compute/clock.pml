include lib.bool
include lib.nat

// The clock of the axiom of choice gives all the numbers in order.
val number : nat ⇒? nat = fun x { let n : ∃n, n∈nat | ψ⟨n⟩ ≡ x = χ x; n }

val rec follow : nat ⇒ nat ⇒? bool = fun k n {
  case k { 0 → true | S[k] → let m = number k; if eq m S[n] { follow k m } else { false } }
}

val t0 : {} = println_nat (number 3)
val t1 : {} = println_nat (number 3)
val t2 : {} = if follow 300 1 { print "ok\n" } else { print "error\n" }

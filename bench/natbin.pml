// Factorial of 10 with binary integers (tests/natbin.pml), computed 2^20 times.
include lib.nat

// f applied 2^n times
val rec pow2 : ∀a, nat ⇒ (a ⇒ a) ⇒ a ⇒ a = fun n f x {
  case n { 0 → f x | S[p] → pow2 p f (pow2 p f x) }
}
val times : ∀a, (a ⇒ a) ⇒ a ⇒ a = pow2 20
close pow2 times

include tests.natbin
close fact

val main : {} = println_nat (times (fun r { fact 10 }) b0)

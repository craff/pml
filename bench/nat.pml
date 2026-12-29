// Unary integers: products and remainders.
include lib.nat
close fact add mod

val rec loop : nat ⇒ nat ⇒ nat = fun n acc {
  case n { 0 → acc | S[p] → loop p ((fact 8 + acc) % 7) }
}
close loop
val main : {} = println_nat (loop 100 0)

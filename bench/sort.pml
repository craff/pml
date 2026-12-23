// Insertion sort of lists of unary integers, with an order given as a record.
include lib.nat
include lib.list
include lib.order
include lib.list_insert_sort

close isort add mul mod sum

val rec gen : nat ⇒ nat ⇒ list⟨nat⟩ = fun n x {
  case n { 0 → [] | S[p] → x :: gen p ((x * 17 + 11) % 101) }
}
val rec loop : nat ⇒ list⟨nat⟩ ⇒ nat ⇒ nat = fun n l acc {
  case n { 0 → acc | S[p] → loop p l ((acc + sum (isort nat_order l)) % 7) }
}
close loop gen
val main : {} = println_nat (loop 100 (gen 400 1) 0)

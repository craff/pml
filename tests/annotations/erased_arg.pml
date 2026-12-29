// ERROR: uses n
include lib.nat
include lib.bool
include lib.list
val rec f : nat ⇒ nat ⇒ nat = fun #erased n m { case n { 0 → m | S[p] → f p S[m] } }
val rec again : nat ⇒ {} = fun n { case n { 0 → {} | S[p] → println_nat (f n n); again p } }
val _ : {} = again 2

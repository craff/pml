// ERROR: the program needs this case analysis
include lib.nat
include lib.bool
include lib.list
val rec g : nat ⇒ nat = fun n { case #erased n { 0 → 1 | S[p] → g p } }
val rec again : nat ⇒ {} = fun n { case n { 0 → {} | S[p] → println_nat (g n); again p } }
val _ : {} = again 2

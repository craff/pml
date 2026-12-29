// ERROR: the program computes m
include lib.nat
include lib.bool
include lib.list
val rec g : nat ⇒ nat = fun n { let #erased m = S[n]; case n { 0 → m | S[p] → g p } }
val rec again : nat ⇒ {} = fun n { case n { 0 → {} | S[p] → println_nat (g n); again p } }
val _ : {} = again 2

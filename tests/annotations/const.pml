// ERROR: this value is not computed by the compiler
include lib.nat
include lib.bool
include lib.list
val rec again : nat ⇒ {} = fun n { case n { 0 → {} | S[p] → println_nat (#const add n 2); again p } }
val _ : {} = again 2

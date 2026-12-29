// ERROR: is not a jump
include lib.nat
include lib.bool
include lib.list
val rec #loop sum : list⟨nat⟩ ⇒ nat = fun l { case l { [] → 0 | x::l → add x (sum l) } }
val rec again : nat ⇒ {} = fun n { case n { 0 → {} | S[p] → println_nat (sum (n::[])); again p } }
val _ : {} = again 2

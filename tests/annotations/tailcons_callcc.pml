// ERROR: the type of the function allows continuations
include lib.nat
include lib.bool
include lib.list
val rec down : nat → list⟨nat⟩ = fun n { case n { 0 → [] | S[p] → n :: #tailcons down p } }
val _ : {} = delim { case down 3 { [] → {} | n::_ → print_nat n } }

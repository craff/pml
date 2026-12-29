// ERROR: the result must be returned
include lib.nat
include lib.bool
include lib.list
val rec len : list⟨nat⟩ ⇒ nat = fun l {
  case l { [] → 0 | _::l → let n = #tailcons len l; case n { 0 → 1 | S[p] → S[S[p]] } }
}
val rec again : nat ⇒ {} = fun n { case n { 0 → {} | S[p] → println_nat (len (n::[])); again p } }
val _ : {} = again 2

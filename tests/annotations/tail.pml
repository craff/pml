// ERROR: this is not a tail call
include lib.nat
include lib.bool
include lib.list
val rec len : list⟨nat⟩ ⇒ nat = fun l { case l { [] → 0 | _::l → S[#tail len l] } }
val _ : {} = println_nat (len (1::2::[]))

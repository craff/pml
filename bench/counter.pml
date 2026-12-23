// Binary counter: lists of booleans, with the low bit first.
include lib.nat
include lib.bool
include lib.list

val rec incr : list⟨bool⟩ ⇒ list⟨bool⟩ = fun l {
  case l {
    []   → true :: []
    b::l → if b { false :: incr l } else { true :: l }
  }
}
// f applied 2^n times
val rec pow2 : ∀a, nat ⇒ (a ⇒ a) ⇒ a ⇒ a = fun n f x {
  case n { 0 → f x | S[p] → pow2 p f (pow2 p f x) }
}
close pow2 incr
val print_bit : bool ⇒ {} = fun b { if b { print "1" } else { print "0" } }
val main : {} = iter print_bit (pow2 23 incr []); print "\n"

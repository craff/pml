// Annotations that the compiler accepts, see tests/annotations.sh for the errors.
include lib.nat
include lib.bool
include lib.list
include lib.uint64
include lib.uint64_order
include lib.uint64_rec

val rec #loop append : ∀a, list⟨a⟩ ⇒ list⟨a⟩ ⇒ list⟨a⟩ = fun l m {
  case l { [] → m | x::l → x :: append l m }
}
val rec upto : nat ⇒ nat ⇒ list⟨nat⟩ = fun n x {
  case n { Zero → [] | S[n] → x :: #tailcons upto n S[x] }
}
val rec last : nat ⇒ list⟨nat⟩ ⇒ nat = fun x l { case l { [] → x | y::l → #tail last y l } }
val rec #loop count : ∀n∈nat, ∀d∈uint64, n ≡ to_nat d ⇒ uint64 ⇒ uint64 = fun #erased n d #erased h acc {
  if d =? 0u64 { acc } else {
    use dec64 d {}; let #erased l = to_nat (d - 1u64);
    case #erased n { Zero → ✂ | S[m] → count m (d - 1u64) {} (acc + d) }
  }
}
val rec copy : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ uint64 = fun d acc {
  case d { 0u64 → acc | p + 1u64 → #tail copy p (acc + p.int) }
}
close append upto last
val main : {} =
  println_nat (last 0 (append (upto 3 0) (upto (#const 4) 0)));
  println_nat (to_nat (count (to_nat 5u64) 5u64 {} 0u64)); println_nat (to_nat (copy (sized 5u64) 0u64))

// All the solutions of the problem of the queens, as in the benchmarks of Koka: lists of
// lists, that share their ends. The version in C only counts the solutions.
include lib.bool
include lib.nat
include lib.list
include lib.uint64

type sol = list⟨uint64⟩

val rec safe : uint64 ⇒ uint64 ⇒ sol ⇒ bool = fun q d l {
  case l {
    []   → true
    x::l → if q =? x { false } else { if q =? x + d { false } else { if q + d =? x { false }
           else { safe q (d + 1u64) l } } }
  }
}
val with_queen : uint64 ⇒ sol ⇒ list⟨sol⟩ ⇒ list⟨sol⟩ = fun q l acc { (q::l) :: acc }
// The unary integer is the same as [q].
val rec add_queens : nat ⇒ uint64 ⇒ sol ⇒ list⟨sol⟩ ⇒ list⟨sol⟩ = fun n q l acc {
  case n {
    Zero → acc
    S[n] → add_queens n (q - 1u64) l (if safe q 1u64 l { with_queen q l acc } else { acc })
  }
}
val rec extend : nat ⇒ uint64 ⇒ list⟨sol⟩ ⇒ list⟨sol⟩ ⇒ list⟨sol⟩ = fun n size acc ls {
  case ls { [] → acc | l::ls → extend n size (add_queens n size l acc) ls }
}
val rec find : nat ⇒ uint64 ⇒ nat ⇒ list⟨sol⟩ = fun n size k {
  case k { Zero → [] :: [] | S[k] → extend n size [] (find n size k) }
}
val rec length64 : list⟨sol⟩ ⇒ uint64 ⇒ uint64 = fun l n {
  case l { [] → n | x::l → length64 l (n + 1u64) }
}
val rec print_digits : nat ⇒ uint64 ⇒ {} = fun k n {
  case k {
    Zero → {}
    S[k] → if n =? 0u64 { {} } else {
      print_digits k (n / 2u64);
      if n % 2u64 =? 0u64 { print "0" } else { print "1" } }
  }
}
close find length64 print_digits
val main : {} = print_digits 64 (length64 (find 13 13u64 13) 0u64); print "\n"

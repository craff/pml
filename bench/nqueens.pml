// All the solutions of the problem of the queens, as in the benchmarks of Koka: lists of
// lists, that share their ends. The version in C only counts the solutions.
include lib.bool
include lib.nat
include lib.list
include lib.uint64
include lib.uint64_rec

type sol = list⟨uint64⟩

val rec safe : uint64 ⇒ uint64 ⇒ sol ⇒ bool = fun q d l {
  case l {
    []   → true
    x::l → if q =? x { false } else { if q =? x + d { false } else { if q + d =? x { false }
           else { safe q (d + 1u64) l } } }
  }
}
val with_queen : uint64 ⇒ sol ⇒ list⟨sol⟩ ⇒ list⟨sol⟩ = fun q l acc { (q::l) :: acc }
val rec #loop add_queens : ∀o, sized64⟨o⟩ ⇒ sol ⇒ list⟨sol⟩ ⇒ list⟨sol⟩ = fun q l acc {
  case q {
    0u64 → acc
    p + 1u64 →
      let q = p.int + 1u64;
      add_queens p l (if safe q 1u64 l { with_queen q l acc } else { acc })
  }
}
val rec #loop extend : uint64 ⇒ list⟨sol⟩ ⇒ list⟨sol⟩ ⇒ list⟨sol⟩ = fun size acc ls {
  case ls { [] → acc | l::ls → extend size (add_queens (sized size) l acc) ls }
}
val rec find : ∀o, uint64 ⇒ sized64⟨o⟩ ⇒ list⟨sol⟩ = fun size k {
  case k {
    0u64 → [] :: []
    k + 1u64 → extend size [] (find size k)
  }
}
val rec #loop length64 : list⟨sol⟩ ⇒ uint64 ⇒ uint64 = fun l n {
  case l { [] → n | x::l → length64 l (n + 1u64) }
}
val rec print_digits : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ {} = fun k n {
  case k {
    0u64 → {}
    k + 1u64 → if n =? 0u64 { {} } else {
      print_digits k (n / 2u64);
      if n % 2u64 =? 0u64 { print "0" } else { print "1" } }
  }
}
close find length64 sized print_digits
val main : {} = print_digits (sized 64u64) (length64 (find 13u64 (sized 13u64)) 0u64); print "\n"

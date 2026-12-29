// The number of solutions of the problem of the queens. There is a task for each position of
// the first two queens.
include lib.bool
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
// The sum of [f] on the ways to add a queen, from the row [q] to 1.
val rec #loop add_queen : ∀o, sized64⟨o⟩ ⇒ (sol ⇒ uint64) ⇒ sol ⇒ uint64 ⇒ uint64 = fun q f l acc {
  case q {
    0u64 → acc
    p + 1u64 →
      let q = p.int + 1u64;
      add_queen p f l (if safe q 1u64 l { acc + f (q::l) } else { acc })
  }
}
// The number of ways to add [k] queens.
val rec count : ∀o, uint64 ⇒ sized64⟨o⟩ ⇒ sol ⇒ uint64 = fun size k l {
  case k { 0u64 → 1u64 | p + 1u64 → add_queen (sized size) (fun l { count size p l }) l 0u64 }
}
type tasks = list⟨parallel⟨uint64⟩⟩
val add_task : uint64 ⇒ sol ⇒ tasks ⇒ tasks = fun size l acc {
  (parallel { count size (sized (size - 2u64)) l }) :: acc }
val rec #loop start : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ sol ⇒ tasks ⇒ tasks = fun q size l acc {
  case q {
    0u64 → acc
    p + 1u64 →
      let q = p.int + 1u64;
      start p size l (if safe q 1u64 l { add_task size (q::l) acc } else { acc })
  }
}
val rec #loop start_all : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ tasks ⇒ tasks = fun q size acc {
  case q { 0u64 → acc
         | p + 1u64 → start_all p size (start (sized size) size ((p.int + 1u64) :: []) acc) }
}
val rec #loop sum : tasks ⇒ uint64 ⇒ uint64 = fun l acc {
  case l { [] → acc | x::l → sum l (acc + force x) }
}
val rec print_digits : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ {} = fun k n {
  case k {
    0u64 → {}
    k + 1u64 → if n =? 0u64 { {} } else {
      print_digits k (n / 2u64);
      if n % 2u64 =? 0u64 { print "0" } else { print "1" } }
  }
}
close start_all sum sized print_digits
val main : {} = print_digits (sized 64u64) (sum (start_all (sized 13u64) 13u64 []) 0u64); print "\n"

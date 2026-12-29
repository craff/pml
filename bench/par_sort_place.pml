// The same as bench/par_sort.pml, but the cells of the lists are always used again: nothing
// is allocated, except the first copy of the list. This is slower for long lists, because
// their cells are not next to each other in the memory.
include lib.bool
include lib.nat
include lib.list
include lib.uint64

val rec merge : list⟨uint64⟩ ⇒ list⟨uint64⟩ ⇒ list⟨uint64⟩ = fun l1 l2 {
  case l1 {
    []     → l2
    x1::r1 → case l2 {
      []     → l1
      x2::r2 → if x1 ≤ x2 { update l1 (x1 :: merge r1 l2) } else { update l2 (x2 :: merge l1 r2) }
    }
  }
}

type halves = { left : list⟨uint64⟩; right : list⟨uint64⟩ }
val rec split : list⟨uint64⟩ ⇒ list⟨uint64⟩ ⇒ list⟨uint64⟩ ⇒ halves = fun l left right {
  case l {
    []   → { left = left, right = right }
    x::r → split r (update l (x::right)) left
  }
}

// Sort at most 2^k elements.
val rec msort : nat ⇒ list⟨uint64⟩ ⇒ list⟨uint64⟩ = fun k l {
  case k {
    Zero → l
    S[k] → let h = split l [] [];
           merge (msort k h.left) (msort k h.right)
  }
}
val rec par_sort : nat ⇒ nat ⇒ list⟨uint64⟩ ⇒ list⟨uint64⟩ = fun d k l {
  case d {
    Zero → msort k l
    S[d] → case k {
      Zero → l
      S[k] → let h = split l [] [];
             // the task must not contain the other half, which is updated by this thread
             let hl = h.left; let hr = h.right;
             let left = parallel { par_sort d k hl };
             let right = par_sort d k hr;
             merge (force left) right
    }
  }
}

// Add 2^k elements to l.
type state = { x : uint64; l : list⟨uint64⟩ }
val rec gen : nat ⇒ state ⇒ state = fun k s {
  case k {
    Zero → { x = (s.x * 1103515245u64 + 12345u64) % 2147483648u64, l = s.x :: s.l }
    S[k] → gen k (gen k s)
  }
}
val rec copy : list⟨uint64⟩ ⇒ list⟨uint64⟩ = fun l { case l { [] → [] | x::l → x :: copy l } }
val rec hash : list⟨uint64⟩ ⇒ uint64 ⇒ uint64 = fun l acc {
  case l { [] → acc | x::l → hash l ((acc * 31u64 + x) % 1099511627776u64) }
}
val rec print_digits : nat ⇒ uint64 ⇒ {} = fun k n {
  case k {
    Zero → {}
    S[k] → if n =? 0u64 { {} } else {
      print_digits k (n / 2u64);
      if n % 2u64 =? 0u64 { print "0" } else { print "1" } }
  }
}
close msort par_sort copy gen hash print_digits
val rec loop : nat ⇒ list⟨uint64⟩ ⇒ uint64 ⇒ uint64 = fun n l acc {
  case n { Zero → acc | S[n] → loop n l (hash (par_sort 6 20 (copy l)) acc) }
}
val main : {} = print_digits 64 (loop 3 (gen 20 { x = 1u64, l = [] }).l 0u64); print "\n"

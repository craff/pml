// The same sort as bench/par_sort.pml, but the merges are also parallel: a sorted list is given piece by
// piece, and a merge starts when it has the first piece of each half.
include lib.bool
include lib.nat
include lib.list
include lib.uint64

val rec merge : list⟨uint64⟩ ⇒ list⟨uint64⟩ ⇒ list⟨uint64⟩ = fun l1 l2 {
  case l1 {
    []     → l2
    x1::r1 → case l2 {
      []     → l1
      x2::r2 → if x1 ≤ x2 { x1 :: merge r1 l2 } else { x2 :: merge l1 r2 }
    }
  }
}

type halves = { left : list⟨uint64⟩; right : list⟨uint64⟩ }
val rec split : list⟨uint64⟩ ⇒ list⟨uint64⟩ ⇒ list⟨uint64⟩ ⇒ halves = fun l left right {
  case l {
    []   → { left = left, right = right }
    x::l → split l (x::right) left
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

// A sorted list in pieces. The next ones are computed in parallel.
type rec pieces = [End; Piece of { items : list⟨uint64⟩; next : parallel⟨pieces⟩ }]
type next = parallel⟨pieces⟩

// Merge two lists that start with [l1] and [l2]. The first piece starts with the reverse of [acc] and it has
// [n+1] more elements, or it is the end of one of the lists.
val rec merge_pieces : nat ⇒ list⟨uint64⟩ ⇒ next ⇒ list⟨uint64⟩ ⇒ next ⇒ list⟨uint64⟩ ⇒ pieces =
  fun n l1 next1 l2 next2 acc {
    case l1 {
      []     → case force next1 {
        End      → Piece[{ items = rev_app acc l2, next = next2 }]
        Piece[p] → merge_pieces n p.items p.next l2 next2 acc
      }
      x1::r1 → case l2 {
        []     → case force next2 {
          End      → Piece[{ items = rev_app acc l1, next = next1 }]
          Piece[p] → merge_pieces n l1 next1 p.items p.next acc
        }
        x2::r2 →
          if x1 ≤ x2 {
            case n {
              Zero → Piece[{ items = rev_app (x1::acc) []
                           , next  = parallel { merge_pieces 4095 r1 next1 l2 next2 [] } }]
              S[n] → merge_pieces n r1 next1 l2 next2 (x1::acc)
            }
          } else {
            case n {
              Zero → Piece[{ items = rev_app (x2::acc) []
                           , next  = parallel { merge_pieces 4095 l1 next1 r2 next2 [] } }]
              S[n] → merge_pieces n l1 next1 r2 next2 (x2::acc)
            }
          }
      }
    }
  }

val rec par_sort : nat ⇒ nat ⇒ list⟨uint64⟩ ⇒ next = fun d k l {
  case d {
    Zero → parallel { Piece[{ items = msort k l, next = parallel { End } }] }
    S[d] → case k {
      Zero → parallel { Piece[{ items = l, next = parallel { End } }] }
      S[k] → parallel {
        let h = split l [] [];
        let left = par_sort d k h.left;
        merge_pieces 4095 [] left [] (par_sort d k h.right) [] }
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
val rec hash : list⟨uint64⟩ ⇒ uint64 ⇒ uint64 = fun l acc {
  case l { [] → acc | x::l → hash l ((acc * 31u64 + x) % 1099511627776u64) }
}
val rec hash_pieces : pieces ⇒ uint64 ⇒ uint64 = fun p acc {
  case p { End → acc | Piece[p] → hash_pieces (force p.next) (hash p.items acc) }
}
val rec print_digits : nat ⇒ uint64 ⇒ {} = fun k n {
  case k {
    Zero → {}
    S[k] → if n =? 0u64 { {} } else {
      print_digits k (n / 2u64);
      if n % 2u64 =? 0u64 { print "0" } else { print "1" } }
  }
}
close msort par_sort gen hash_pieces print_digits
val rec loop : nat ⇒ list⟨uint64⟩ ⇒ uint64 ⇒ uint64 = fun n l acc {
  case n { Zero → acc | S[n] → loop n l (hash_pieces (force (par_sort 6 20 l)) acc) }
}
val main : {} = print_digits 64 (loop 3 (gen 20 { x = 1u64, l = [] }).l 0u64); print "\n"

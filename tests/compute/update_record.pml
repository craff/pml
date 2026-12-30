include lib.nat
include lib.uint64
include tests.compute.print

type rec tree = [ Leaf ; Node of { l : tree ; k : uint64 ; r : tree } ]

val rec sum : nat ⇒ tree ⇒ uint64 = fun n t {
  case n {
    Zero → 0u64
    S[n] → case t { Leaf → 1u64 | Node[c] → c.k + 2u64 * sum n c.l + 3u64 * sum n c.r }
  }
}

val rec make : nat ⇒ uint64 ⇒ tree = fun n k {
  case n { Zero → Leaf | S[n] → Node[{ l = make n (k + 1u64), k = k, r = make n (k + 2u64) }] }
}

// all the fields change: the old record is not read
val rec replace : nat ⇒ tree ⇒ uint64 ⇒ tree = fun n t k {
  case n {
    Zero → case t { Leaf → Leaf | Node[c] → update t (Node[{ l = Leaf, k = k, r = Leaf }]) }
    S[n] → replace n t k
  }
}

// the first name of the record is not used where the update is done
val rec twice : nat ⇒ tree ⇒ uint64 ⇒ tree = fun n t k {
  case n {
    Zero →
      case t {
        Leaf    → Leaf
        Node[c] →
          case t {
            Leaf    → c.l
            Node[d] → update t (Node[{ l = d.l, k = k, r = d.r }])
          }
      }
    S[n] → twice n t k
  }
}

val show_tree : tree ⇒ {} = fun t { print_nat (to_nat (sum 5 t)); print "\n" }

val main : {} =
  show_tree (replace 1 (make 2 5u64) 7u64);
  show_tree (twice 1 (make 2 5u64) 7u64)

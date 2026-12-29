// The same as bench/binary_trees.pml, where the trees of each depth are split in 2^5 tasks.
include lib.bool
include lib.nat
include lib.uint64

type rec tree = [ Leaf ; Node of { l : tree ; r : tree } ]

val rec make : nat ⇒ tree = fun d {
  case d { Zero → Node[{ l = Leaf, r = Leaf }] | S[d] → Node[{ l = make d, r = make d }] }
}
val rec count : tree ⇒ uint64 = fun t {
  case t { Leaf → 0u64 | Node[c] → count c.l + count c.r + 1u64 }
}
// 2^k trees with this depth
val rec trees : nat ⇒ nat ⇒ uint64 = fun k d {
  case k { Zero → count (make d) | S[k] → trees k d + trees k d }
}
// The same, with at most 2^p tasks.
val rec par_trees : nat ⇒ nat ⇒ nat ⇒ uint64 = fun p k d {
  case p {
    Zero → trees k d
    S[p] → case k {
      Zero → count (make d)
      S[k] → let x = parallel { par_trees p k d }; let y = par_trees p k d; force x + y
    }
  }
}
// Twice more trees when the depth decreases.
val rec all : nat ⇒ nat ⇒ uint64 ⇒ uint64 = fun d k acc {
  case d { Zero → acc | S[d] → all d S[k] ((acc * 31u64 + par_trees 5 k d) % 1099511627776u64) }
}
val rec print_digits : nat ⇒ uint64 ⇒ {} = fun k n {
  case k {
    Zero → {}
    S[k] → if n =? 0u64 { {} } else {
      print_digits k (n / 2u64);
      if n % 2u64 =? 0u64 { print "0" } else { print "1" } }
  }
}
close make count trees par_trees all print_digits
val main : {} =
  let long = make 20;
  let n = all 20 2 0u64;
  print_digits 64 (n + count long); print "\n"

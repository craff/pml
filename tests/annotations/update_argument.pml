// ERROR: no update, k is read after
include lib.bool
include lib.nat
include lib.uint64
type rec tree = [ Leaf ; Node of { l : tree ; k : uint64 } ]
val rec sum : tree ⇒ uint64 = fun t { case t { Leaf → 0u64 | Node[n] → sum n.l + n.k } }
// The caller still knows the record in the block of the constructor.
val rec grow : tree ⇒ uint64 ⇒ tree = fun t x {
  case t { Leaf → Node[{ l = Leaf, k = x }]
  | Node[n] → let l = grow n.l x; update t (Node[{ l = l, k = n.k + x }]) }
}
// Too long for the compiler.
val rec long : nat ⇒ uint64 ⇒ uint64 = fun n x {
  case n { 0 → x % 9u64 + 1u64 | S[n] → long n (long n x) }
}
close sum grow long
val main : {} = case grow Leaf (long 18 3u64) { Leaf → {} | Node[n] →
  let u = grow (Node[n]) 5u64;
  if sum u =? n.k { print "0\n" } else { print "+\n" }
}

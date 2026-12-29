include lib.nat
include lib.bool
include lib.uint64

// The nodes of a tree are written again by a function which gets the tree and its new child.
type rec tree = [ Leaf ; Node of { red : bool ; l : tree ; k : uint64 ; r : tree } ]

val node : tree ⇒ tree ⇒ tree = fun t l {
  case t { Leaf → Leaf | Node[n] → update t (Node[{ red = n.red, l = l, k = n.k, r = n.r }]) }
}
// Rotation when the child is red: the two blocks are exchanged.
val turn : tree ⇒ tree ⇒ tree = fun t r {
  case t { Leaf → Leaf | Node[n] → case r {
    Leaf    → update t (Node[{ red = n.red, l = n.l, k = n.k, r = r }])
    Node[a] → if a.red {
        let b = a.l;
        let x = update t (Node[{ red = true, l = n.l, k = n.k, r = b }]);
        update r (Node[{ red = false, l = x, k = a.k, r = a.r }])
      } else { update t (Node[{ red = n.red, l = n.l, k = n.k, r = r }]) } } }
}
val rec insert : tree ⇒ uint64 ⇒ tree = fun t k {
  case t { Leaf → Node[{ red = k % 3u64 =? 0u64, l = Leaf, k = k, r = Leaf }]
  | Node[n] → if k < n.k { let l = insert n.l k; node t l }
              else { let r = insert n.r k; turn t r } }
}
val rec fill : nat ⇒ uint64 ⇒ tree ⇒ tree = fun n x t {
  case n { 0 → t | S[n] → fill n ((x * 77u64 + 3u64) % 1009u64) (insert t x) }
}
// Are the keys sorted ?
val rec sorted : tree ⇒ uint64 ⇒ uint64 ⇒ bool = fun t a b {
  case t { Leaf → true
  | Node[n] → if n.k < a { false } else { if b < n.k { false } else {
                if sorted n.l a n.k { sorted n.r n.k b } else { false } } } }
}
val rec size : tree ⇒ uint64 = fun t { case t { Leaf → 0u64 | Node[n] → size n.l + 1u64 + size n.r } }
close fill insert sorted size
val say : bool ⇒ {} = fun b { if b { print "yes\n" } else { print "no\n" } }
val _ : {} = let t = fill 300 1u64 Leaf; say (size t =? 300u64); say (sorted t 0u64 1009u64)

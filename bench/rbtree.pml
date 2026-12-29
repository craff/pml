// Insertions in a red-black tree without mutation (Okasaki), as in the benchmarks of Koka.
// The version in C uses the trees of the C library.
include lib.bool
include lib.nat
include lib.uint64

type color = [ Red ; Black ]
type rec tree = [ Leaf ; Node of { c : color ; l : tree ; k : uint64 ; v : bool ; r : tree } ]

val node : color ⇒ tree ⇒ uint64 ⇒ bool ⇒ tree ⇒ tree = fun c l k v r {
  Node[{ c = c, l = l, k = k, v = v, r = r }] }
val is_red : tree ⇒ bool = fun t {
  case t { Leaf → false | Node[n] → case n.c { Red → true | Black → false } } }

type fields = { c : color ; l : tree ; k : uint64 ; v : bool ; r : tree }

// The left subtree has the root [a], which is red: is its right subtree red too?
val left_right : tree ⇒ fields ⇒ uint64 ⇒ bool ⇒ tree ⇒ tree = fun l a k v r {
  case a.r {
    Leaf    → node Black l k v r
    Node[b] → case b.c {
      Red   → node Red (node Black a.l a.k a.v b.l) b.k b.v (node Black b.r k v r)
      Black → node Black l k v r } }
}
val balance_left : tree ⇒ uint64 ⇒ bool ⇒ tree ⇒ tree = fun l k v r {
  case l {
    Leaf    → node Black l k v r
    Node[a] → case a.c {
      Black → node Black l k v r
      Red   → case a.l {
        Leaf    → left_right l a k v r
        Node[b] → case b.c {
          Red   → node Red (node Black b.l b.k b.v b.r) a.k a.v (node Black a.r k v r)
          Black → left_right l a k v r } } } }
}
val right_right : tree ⇒ uint64 ⇒ bool ⇒ tree ⇒ fields ⇒ tree = fun l k v r a {
  case a.r {
    Leaf    → node Black l k v r
    Node[b] → case b.c {
      Red   → node Red (node Black l k v a.l) a.k a.v (node Black b.l b.k b.v b.r)
      Black → node Black l k v r } }
}
val balance_right : tree ⇒ uint64 ⇒ bool ⇒ tree ⇒ tree = fun l k v r {
  case r {
    Leaf    → node Black l k v r
    Node[a] → case a.c {
      Black → node Black l k v r
      Red   → case a.l {
        Leaf    → right_right l k v r a
        Node[b] → case b.c {
          Red   → node Red (node Black l k v b.l) b.k b.v (node Black b.r a.k a.v a.r)
          Black → right_right l k v r a } } } }
}
val rec ins : tree ⇒ uint64 ⇒ bool ⇒ tree = fun t k v {
  case t {
    Leaf    → node Red Leaf k v Leaf
    Node[n] → case n.c {
      Red   → if k < n.k { node Red (ins n.l k v) n.k n.v n.r } else {
              if n.k < k { node Red n.l n.k n.v (ins n.r k v) } else { node Red n.l k v n.r } }
      Black → if k < n.k { balance_left (ins n.l k v) n.k n.v n.r } else {
              if n.k < k { balance_right n.l n.k n.v (ins n.r k v) }
              else { node Black n.l k v n.r } } } }
}
val insert : tree ⇒ uint64 ⇒ bool ⇒ tree = fun t k v {
  let t = ins t k v;
  case t { Leaf → t | Node[n] → node Black n.l n.k n.v n.r }
}

type state = { x : uint64 ; t : tree }
val step : state ⇒ state = fun s {
  let x = s.x;
  { x = (x * 1103515245u64 + 12345u64) % 2147483648u64,
    t = insert s.t (x / 1024u64) (x % 10u64 =? 0u64) }
}
val rec repeat : nat ⇒ state ⇒ state = fun n s {
  case n { Zero → step s | S[n] → repeat n (repeat n s) }
}
// Number of keys with the value true.
val rec count : tree ⇒ uint64 ⇒ uint64 = fun t acc {
  case t {
    Leaf    → acc
    Node[n] → count n.r (count n.l (if n.v { acc + 1u64 } else { acc }))
  }
}
val rec print_digits : nat ⇒ uint64 ⇒ {} = fun k n {
  case k {
    Zero → {}
    S[k] → if n =? 0u64 { {} } else {
      print_digits k (n / 2u64);
      if n % 2u64 =? 0u64 { print "0" } else { print "1" } }
  }
}
close repeat count print_digits
val main : {} =
  print_digits 64 (count (repeat 20 { x = 1u64, t = Leaf }).t 0u64); print "\n"

// The same as bench/rbtree.pml, but the nodes are always used again: only the new keys are
// allocated. This is what Koka does for the other program, with counters of references.
include lib.bool
include lib.nat
include lib.uint64

type color = [ Red ; Black ]
type rec tree = [ Leaf ; Node of { c : color ; l : tree ; k : uint64 ; v : bool ; r : tree } ]

// The left subtree of [t] becomes [l], whose root is red: is its right subtree red too?
val left_right : tree ⇒ tree ⇒ tree = fun t l {
  case t { Leaf → t | Node[n] → case l {
    Leaf    → update t (Node[{ c = Black, l = l, k = n.k, v = n.v, r = n.r }])
    Node[a] →
  let m = a.r;
  case m {
    Leaf    → update t (Node[{ c = Black, l = l, k = n.k, v = n.v, r = n.r }])
    Node[b] → case b.c {
      Red   → let bl = b.l; let br = b.r; let k = b.k; let v = b.v;
              let x = update l (Node[{ c = Black, l = a.l, k = a.k, v = a.v, r = bl }]);
              let y = update t (Node[{ c = Black, l = br, k = n.k, v = n.v, r = n.r }]);
              update m (Node[{ c = Red, l = x, k = k, v = v, r = y }])
      Black → update t (Node[{ c = Black, l = l, k = n.k, v = n.v, r = n.r }]) } } } }
}
val balance_left : tree ⇒ tree ⇒ tree = fun t l {
  case t { Leaf → t | Node[n] → case l {
    Leaf    → update t (Node[{ c = Black, l = l, k = n.k, v = n.v, r = n.r }])
    Node[a] → case a.c {
      Black → update t (Node[{ c = Black, l = l, k = n.k, v = n.v, r = n.r }])
      Red   → let m = a.l; case m {
        Leaf    → left_right t l
        Node[b] → case b.c {
          Red   → let ar = a.r;
                  let x = update m (Node[{ c = Black, l = b.l, k = b.k, v = b.v, r = b.r }]);
                  let y = update t (Node[{ c = Black, l = ar, k = n.k, v = n.v, r = n.r }]);
                  update l (Node[{ c = Red, l = x, k = a.k, v = a.v, r = y }])
          Black → left_right t l } } } } }
}
val right_right : tree ⇒ tree ⇒ tree = fun t r {
  case t { Leaf → t | Node[n] → case r {
    Leaf    → update t (Node[{ c = Black, l = n.l, k = n.k, v = n.v, r = r }])
    Node[a] →
  let m = a.r;
  case m {
    Leaf    → update t (Node[{ c = Black, l = n.l, k = n.k, v = n.v, r = r }])
    Node[b] → case b.c {
      Red   → let al = a.l;
              let x = update t (Node[{ c = Black, l = n.l, k = n.k, v = n.v, r = al }]);
              let y = update m (Node[{ c = Black, l = b.l, k = b.k, v = b.v, r = b.r }]);
              update r (Node[{ c = Red, l = x, k = a.k, v = a.v, r = y }])
      Black → update t (Node[{ c = Black, l = n.l, k = n.k, v = n.v, r = r }]) } } } }
}
val balance_right : tree ⇒ tree ⇒ tree = fun t r {
  case t { Leaf → t | Node[n] → case r {
    Leaf    → update t (Node[{ c = Black, l = n.l, k = n.k, v = n.v, r = r }])
    Node[a] → case a.c {
      Black → update t (Node[{ c = Black, l = n.l, k = n.k, v = n.v, r = r }])
      Red   → let m = a.l; case m {
        Leaf    → right_right t r
        Node[b] → case b.c {
          Red   → let bl = b.l; let br = b.r; let k = b.k; let v = b.v;
                  let x = update t (Node[{ c = Black, l = n.l, k = n.k, v = n.v, r = bl }]);
                  let y = update r (Node[{ c = Black, l = br, k = a.k, v = a.v, r = a.r }]);
                  update m (Node[{ c = Red, l = x, k = k, v = v, r = y }])
          Black → right_right t r } } } } }
}
val rec ins : tree ⇒ uint64 ⇒ bool ⇒ tree = fun t k v {
  case t {
    Leaf    → Node[{ c = Red, l = Leaf, k = k, v = v, r = Leaf }]
    Node[n] → case n.c {
      Red   → if k < n.k {
                let l = ins n.l k v;
                update t (Node[{ c = Red, l = l, k = n.k, v = n.v, r = n.r }]) } else {
              if n.k < k {
                let r = ins n.r k v;
                update t (Node[{ c = Red, l = n.l, k = n.k, v = n.v, r = r }]) }
              else { update t (Node[{ c = Red, l = n.l, k = k, v = v, r = n.r }]) } }
      Black → if k < n.k { let l = ins n.l k v; balance_left t l } else {
              if n.k < k { let r = ins n.r k v; balance_right t r }
              else { update t (Node[{ c = Black, l = n.l, k = k, v = v, r = n.r }]) } } } }
}
val insert : tree ⇒ uint64 ⇒ bool ⇒ tree = fun t k v {
  let t = ins t k v;
  case t { Leaf → t | Node[n] → update t (Node[{ c = Black, l = n.l, k = n.k, v = n.v, r = n.r }]) }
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

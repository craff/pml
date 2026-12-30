// ERROR: no update
include lib.nat
include lib.uint64
type rec tree = [ Leaf ; Node of { l : tree ; k : uint64 ; r : tree } ]
type two = { a : tree ; b : tree }
val say : tree ⇒ {} = fun t { case t { Leaf → print "leaf " | Node[c] → (case c.l { Leaf → print "leaf-" | Node[_] → print "node-" }); if c.k < 50u64 { print "small " } else { print "big " } } }
val rec long : nat ⇒ uint64 ⇒ uint64 = fun n x { case n { 0 → x % 9u64 + 1u64 | S[n] → long n (long n x) } }
val rec make : nat ⇒ uint64 ⇒ tree = fun n k { case n { Zero → Leaf | S[n] → Node[{ l = make n k, k = k, r = make n k }] } }
val rec both : nat ⇒ (uint64 ⇒ tree) ⇒ two = fun n f { case n { Zero → let b = f 100u64; let a = f 1u64; { a = a, b = b } | S[n] → both n f } }
close long make both
val g : tree ⇒ {} = fun t {
  case t { Leaf → print "leaf" | Node[c] →
    let p = both 1 (fun k { update t (Node[{ l = Leaf, k = k, r = Leaf }]) });
    say p.a; say p.b; print "\n" } }
val main : {} = g (make 2 (long 18 3u64))

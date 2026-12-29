// ERROR: no update
include lib.nat
include lib.uint64
type r = { x : uint64 ; y : uint64 }
type p = { a : r ; b : r }
val rec long : nat ⇒ uint64 ⇒ uint64 = fun n x { case n { 0 → x % 9u64 + 1u64 | S[n] → long n (long n x) } }
val say : uint64 ⇒ {} = fun x { if x < 50u64 { print "small " } else { print "big " } }
val rec mk : nat ⇒ uint64 ⇒ r = fun n s { case n { 0 → { x = s, y = s + 1u64 } | S[n] → mk n s } }
val rec bump : nat ⇒ r ⇒ r = fun n t { case n { 0 → update t { x = t.x, y = t.y + 100u64 } | S[n] → bump n t } }
val rec val_ : nat ⇒ r ⇒ uint64 = fun n t { case n { 0 → t.x + t.y | S[n] → val_ n t } }
close long mk bump val_

type rec tree = [ Leaf ; Node of { l : tree ; k : uint64 ; r : tree } ]
val rec key : nat ⇒ { l : tree ; k : uint64 ; r : tree } ⇒ uint64 = fun n t { case n { 0 → if t.k < 50u64 { t.k } else { case t.l { Leaf → 60u64 | Node[_] → 70u64 } } | S[n] → key n t } }
val rec top : tree ⇒ uint64 = fun t { case t { Leaf → 0u64 | Node[n] → n.k } }
val rec mt : nat ⇒ uint64 ⇒ tree = fun n s { case n { 0 → Leaf | S[n] → Node[{ l = mt n s, k = s, r = mt n s }] } }
close long key top mt
val g : tree ⇒ {} = fun t { case t { Leaf → print "leaf" | Node[n] → let u : tree = update t (Node[{ l = n.l, k = 100u64, r = n.r }]); say (top u); say (key 1 n); print "\n" } }
val main : {} = g (mt 2 (long 18 3u64))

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

val f : uint64 ⇒ {} = fun s { let l : parallel⟨p⟩ = parallel { let t = mk 2 s; let u = bump 1 t; { a = t, b = u } }; let q = force l; say (val_ 1 q.a); say (val_ 1 q.b); print "\n" }
val main : {} = f (long 18 3u64)

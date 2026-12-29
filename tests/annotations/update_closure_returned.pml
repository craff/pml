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

val rec idn : ∀a, nat ⇒ a ⇒ a = fun n x { case n { 0 → x | S[n] → idn n x } }
close idn
type bx = { k : nat ⇒ uint64 ; j : uint64 }
type rs = { u : r ; b : bx }
val rec g : nat ⇒ uint64 ⇒ rs = fun n s { case n { S[n] → g n s | 0 → let t = mk 2 s; let b : bx = idn 1 { k = (fun n { val_ n t }), j = s }; let u = bump 1 t; { u = u, b = b } } }
close g
val f : uint64 ⇒ {} = fun s { let z = g 1 s; say (val_ 1 z.u); say (z.b.k 1); say z.b.j; print "\n" }
val main : {} = f (long 18 3u64)

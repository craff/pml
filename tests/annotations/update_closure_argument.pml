// ERROR: no update
include lib.bool
include lib.nat
include lib.uint64
type r = { x : uint64 ; y : uint64 }
type rec tree = [ Leaf ; Node of { l : tree ; k : uint64 ; r : tree } ]
val rec long : nat ⇒ uint64 ⇒ uint64 = fun n x { case n { 0 → x % 9u64 + 1u64 | S[n] → long n (long n x) } }
val say : uint64 ⇒ {} = fun x { if x < 100u64 { print "small " } else { print "big " } }
val read : r ⇒ uint64 = fun s { s.x + s.y }
val bump : r ⇒ r = fun t { update t { x = t.x, y = t.y + 100u64 } }
val hide : r ⇒ (r ⇒ uint64) ⇒ uint64 = fun a { fun k { k a } }
close long bump read hide say
type w = [ One of r ; Two of { f : r ; s : r } ]  val w0 : r ⇒ r = fun a { if long 3 4u64 < 100u64 { a } else { a } } close w0 val f : uint64 ⇒ {} = fun z { let t : r = { x = z, y = 1u64 };  let h = w0 t; let u = bump t; say (read u); say (read h); say (read u) }
val main : {} = f (long 18 3u64)

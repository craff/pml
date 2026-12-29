// ERROR: no update, y is read after
include lib.bool
include lib.nat
include lib.uint64
type r = { x : uint64 ; y : uint64 }
// Too long for the compiler.
val rec long : nat ⇒ uint64 ⇒ uint64 = fun n x {
  case n { 0 → x % 9u64 + 1u64 | S[n] → long n (long n x) }
}
val rec bump : nat ⇒ r ⇒ r = fun n t {
  case n { 0 → update t { x = t.x, y = t.y + 100u64 } | S[n] → bump n t }
}
val sum : r ⇒ uint64 = fun t { t.x + t.y }
val say : uint64 ⇒ {} = fun x { if x < 100u64 { print "old\n" } else { print "new\n" } }
close long bump
// The first argument is given alone: it is read when the result is applied.
val hide : r ⇒ (r ⇒ uint64) ⇒ uint64 = fun t { fun k { k t } }
val main : {} =
  let t : r = { x = long 18 3u64, y = 1u64 };
  let h = hide t;
  let u = bump 1 t;
  say (sum u); say (h sum); say (sum u)

// The unary numbers are only built from a machine integer.
include lib.bool
include lib.nat
include lib.uint64
val rec loop : nat ⇒ uint64 ⇒ uint64 =
  fun k x { case k { Zero → x | S[k] → loop k (x * 3u64) } }
val _ : {} = if loop (to_nat 5u64) 2u64 =? 486u64 { print "ok\n" } else { print "wrong\n" }

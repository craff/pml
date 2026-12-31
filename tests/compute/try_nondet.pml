// try … with … around functions that are not deterministic, without the file lib/error.pml.
include lib.nat
include lib.uint64

type fails⟨r⟩ = r →ꜝ ∀x:ο, x
val limit : uint64 ⇒ fails⟨uint64⟩ →ꜝ uint64 = fun n fail {
  if n =? 0u64 { fail 3u64 } else { n } }
val test : uint64 ⇒ꜝ {} = fun n {
  try fail { let m = limit n fail; if m =? 5u64 { print "five\n" } else { fail m } }
  with e { if e =? 3u64 { print "three\n" } else { print "other\n" } } finally { print "end\n" } }
val _ : {} = test 5u64
val _ : {} = test 0u64
val _ : {} = test 7u64

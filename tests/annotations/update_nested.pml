// ERROR: no update, a field is read after
include lib.bool
include lib.nat
include lib.uint64
type inner = [ C of { x : uint64 ; y : uint64 } ]
type outer = [ D of inner ]
val rec bump : nat ⇒ inner ⇒ inner = fun n c {
  case n { 0 → case c { C[r] → update c (C[{ x = r.x, y = r.y + 9u64 }]) } | S[n] → bump n c }
}
val y : inner ⇒ uint64 = fun c { case c { C[r] → r.x + r.y } }
val sum : outer ⇒ uint64 = fun d { case d { D[c] → y c } }
// [c] is in the block of [d], or in a field.
val both : outer ⇒ uint64 = fun d { case d { D[c] → let u = bump 5 c; y u + sum d + y u } }
val main : {} = if both (D[C[{ x = 1u64, y = 2u64 }]]) =? 25u64 { print "0\n" } else { print "+\n" }

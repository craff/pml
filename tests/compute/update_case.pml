// The new value is built in the branches of a case analysis.
include lib.bool
include lib.nat
include tests.compute.print
type r = { a : nat; b : nat }
val change : r ⇒ r = fun x { update x (case x.a { Zero → { a = 1, b = x.b } | S[p] → { a = x.b, b = p } }) }
val rec steps : nat ⇒ r ⇒ r = fun n x { case n { Zero → x | S[p] → steps p (change x) } }
val main : {} = let y = steps 5 { a = 3, b = 4 }; println_nat y.a; println_nat y.b

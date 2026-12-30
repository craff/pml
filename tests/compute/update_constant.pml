// The compiler can compute these records, but the program writes in them.
include lib.nat
include tests.compute.print

type r = { a : nat; b : nat }
val mk : nat ⇒ r = fun n { { a = n, b = S[n] } }
val show_r : r ⇒ {} = fun x { println_nat x.a; println_nat x.b }
val swap : r ⇒ r = fun x { update x { a = x.b, b = x.a } }

val here : {} = let x = mk 3; let y = update x { a = x.b, b = x.a }; show_r y
val there : {} = let x = mk 5; show_r (swap x)
val twice : {} = let x = mk 7; show_r (swap (swap x))

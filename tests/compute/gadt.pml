// get uses "check s' x for x" to give the type a to x.
include lib.nat
include lib.bool
include tests.gadt

val t1 : {} = println_nat (get (n 3))

// A function which comes out of get is applied.
val sf : ty⟨nat ⇒ nat⟩ = f (fun x { n (x + 1) })
val t2 : {} = println_nat (get sf 4)
val t3 : {} = println_nat (get (a sf (n 5)))

// A function given to a function.
val app3 : ty⟨(nat ⇒ nat) ⇒ nat⟩ = f (fun g { n (g 3) })
val t4 : {} = println_nat (get (a app3 sf))
val t5 : {} = println_nat (get app3 (fun y { y * 2 }))

// Functions in a pair.
val pf : ty⟨(nat ⇒ nat) × nat⟩ = p sf (n 7)
val t6 : {} = println_nat ((get pf).1 (get pf).2)
val t7 : {} = println_nat (get (p1 pf) 8)

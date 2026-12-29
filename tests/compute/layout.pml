// Positions of the live fields: use --check-flow --log w to see them.
include lib.nat
include tests.compute.print

// Three records with two live fields among a, b and c: one of them needs a
// hole. The field d is never read.
val ab : { a : nat ; b : nat ; ⋯ } ⇒ nat = fun r { r.a + r.b }
val bc : { b : nat ; c : nat ; ⋯ } ⇒ nat = fun r { r.b + r.c }
val ca : { c : nat ; a : nat ; ⋯ } ⇒ nat = fun r { r.c + r.a }
val t1 : {} = println_nat (ab { a = 1, b = 2, d = 0 })
val t2 : {} = println_nat (bc { c = 1, b = 2 })
val t3 : {} = println_nat (ca { d = 0, a = 1, c = 2 })

// The same functions for x, y and z, and a record with all the fields.
val xy : { x : nat ; y : nat ; ⋯ } ⇒ nat = fun r { r.x + r.y }
val yz : { y : nat ; z : nat ; ⋯ } ⇒ nat = fun r { r.y + r.z }
val all : { x : nat ; y : nat ; z : nat ; ⋯ } ⇒ nat = fun r { xy r + yz r }
val t4 : {} = println_nat (all { x = 1, y = 2, z = 3 })
val t5 : {} = println_nat (xy { x = 1, y = 2 })
val t6 : {} = println_nat (yz { z = 1, y = 2 })

// Constructors: C and D are never in the same case.
val f : [ A ; B ; C ] ⇒ nat = fun x { case x { A → 0 | B → 1 | C → 2 } }
val g : [ A ; B ; D ] ⇒ nat = fun x { case x { A → 3 | B → 4 | D → 5 } }
val t7 : {} = println_nat (f A + f B + f C)
val t8 : {} = println_nat (g A + g B + g D)

include lib.nat
include lib.bool

// The result of these calls is not used, but they print something.
val rec count : nat ⇒ nat = fun n { case n { 0 → print "0\n"; 0 | S[p] → print "S"; count p } }
val apply : ∀a b, (a ⇒ b) ⇒ a ⇒ b = fun f x { f x }
val quiet : nat ⇒ nat = fun n { let m = n + n; m * m }
val later : nat ⇒ lazy⟨nat⟩ = fun n { lazy { print "later "; n } }

val t0 : {} = let a = count 2; print "a\n"
val t1 : {} = let a = apply count 3; print "b\n"
val t2 : {} = let f : nat ⇒ nat = fun x { count x }; let a = apply f 1; print "c\n"
val t3 : {} = let a = later 1; let b = force a; let c = force a; print "d\n"

// These ones can be erased.
val t4 : {} = let a = quiet 3; let b = apply quiet 3; print "e\n"
val rec sum : nat ⇒ nat ⇒ nat = fun n acc {
  case n { 0 → acc | S[p] → let proof = quiet n; sum p (n + acc) }
}
val t5 : {} = println_nat (sum 4 0)

// This one has an effect: it gives the result.
val t6 : {} = println_nat (delim { save k { let a : nat = restore k 1; 2 } })

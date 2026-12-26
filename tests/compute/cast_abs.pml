// Constraints on abstract types used in another file and on a type hidden by an
// existential.
include lib.nat
include tests.compute.cast

val t1 : {} = println_nat (get1 c2 2)

// The type b is hidden.
type pack = ∃b, { elt : cast⟨b⟩; app : b ⇒ nat }
val run : pack ⇒ nat = fun p { p.app (get1 p.elt) }
val p : pack = { elt = c2, app = fun f { f 5 } }
val t2 : {} = println_nat (run p)

// The type of f in fun f { f f } can not be found by unification alone: to
// compute the flow, we must wait until d is applied.
include lib.nat

val id : ∀a, a ⇒ a = fun x { x }
val self : ∀a, a ⇒ a = check id for { let d = fun f { f f }; d id }
val t1 : {} = println_nat (self 3)

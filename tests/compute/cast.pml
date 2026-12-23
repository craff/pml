// In get1, the type one is included in the abstract type a. This gives a
// constraint for the flow, to check for all the instances of a.
include lib.nat

val g0 : nat ⇒ nat = fun y { S[y] }
type one = ∃h:ι, h∈((nat ⇒ nat) | h ≡ g0)
type cast⟨a⟩ = [ C of one × (one ⊂ a) ]

val get1 : ∀a, cast⟨a⟩ ⇒ a = fun c {
  case c { C[(x,s)] → check s x for x }
}

val g1 : one = fun z { S[z] }

val c1 : cast⟨nat ⇒ nat⟩ = C[(g1, fun x { x })]
val t1 : {} = println_nat (get1 c1 2)

// Here s x is g0, while x is evaluated.
val c2 : cast⟨nat ⇒ nat⟩ = C[(g1, fun x { g0 })]
val t2 : {} = println_nat (get1 c2 2)

// The constraint goes through another polymorphic function.
val get2 : ∀b, cast⟨b⟩ ⇒ b = fun c { get1 c }
val t3 : {} = println_nat (get2 c2 2)
val get3 : ∀b, cast⟨b⟩ ⇒ b = get1
val t4 : {} = println_nat (get3 c2 2)

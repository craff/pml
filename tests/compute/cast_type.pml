// A constraint on an abstract type constructor.
include lib.nat
val g0 : nat ⇒ nat = fun y { S[y] }
type one = ∃h:ι, h∈((nat ⇒ nat) | h ≡ g0)
type box⟨a⟩ = [ Box of a ]
type hcast⟨f:ο→ο⟩ = [ H of box⟨one⟩ × (box⟨one⟩ ⊂ f⟨nat⟩) ]
val hget : ∀f:ο→ο, hcast⟨f⟩ ⇒ f⟨nat⟩ = fun c {
  case c { H[(x,s)] → check s x for x }
}
type fbox⟨a⟩ = [ Box of nat ⇒ a ]
val g1 : one = fun z { S[z] }
val hc : hcast⟨fbox⟩ = H[(Box[g1], fun x { case x { Box[_] → Box[g0] } })]
val app : fbox⟨nat⟩ ⇒ nat = fun b { case b { Box[f] → f 3 } }
val t : {} = println_nat (app (hget hc))

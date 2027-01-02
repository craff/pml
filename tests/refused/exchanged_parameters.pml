// The parameters are exchanged in the recursive call, so none of them is covariant.
include lib.nat
type rec odd⟨a,b⟩ = [ C of a ⇒ nat ; D of odd⟨b,a⟩ ]
val f : ∀o:κ, odd⟨nat,nat^o⟩ ⇒ odd⟨nat,nat⟩ = fun x { x }

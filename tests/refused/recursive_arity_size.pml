// The same: this type is not monotone.
include lib.nat
def t : (ο→ο)→ο→ο→ο = μ t:((ο→ο)→ο→ο→ο), (f:ο→ο ↦ (a:ο ↦ f))
type rec d = [ Z ; L of t⟨(y:ο ↦ y ⇒ nat),{},d⟩ ]
val w3 : ∀o:κ, d^(o+ₒ1) ⇒ [ Z ; L of d^o ⇒ nat ] = fun x { x }

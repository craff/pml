// Inclusions between types with parameters, for each variance.
include lib.nat
include lib.list
type rec rose⟨a⟩ = [ Node of a × list⟨rose⟨a⟩⟩ ]
type rec nest⟨a⟩ = [ N ; C of a × nest⟨a × a⟩ ]
type corec str⟨a,b⟩ = { get : b ⇒ a ; next : str⟨a,b⟩ }
assert ∀o:κ, rose⟨nat^o⟩ ⊂ rose⟨nat⟩
assert ∀o:κ, nest⟨nat^o⟩ ⊂ nest⟨nat⟩
assert ∀o:κ, str⟨nat^o,nat⟩ ⊂ str⟨nat,nat⟩
assert ∀o:κ, (nat ⇒ nat^o) ⊂ (nat ⇒ nat)
assert ∀o:κ, (nat ⇒ nat) ⊂ (nat^o ⇒ nat)

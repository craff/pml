// Nothing is known about the function [f].
include lib.nat
type rec t⟨f:ο→τ,a:ο⟩ = [ C of ({} | f⟨a⟩ ≡ 0) ; D of t⟨f,a × a⟩ ]
val w : ∀f:ο→τ, ∀o:κ, t⟨f,nat^o⟩ ⇒ t⟨f,nat⟩ = fun x { x }
val g : ∀f:ο→τ, ∀o:κ, f⟨nat^o⟩ ≡ 0 ⇒ f⟨nat⟩ ≡ 0 = fun h {
  let f:ο→τ such that _ : f⟨nat⟩ ≡ 0;
  let o such that h : f⟨nat^o⟩ ≡ 0;
  case (w (C[{}] : t⟨f,nat^o⟩) : t⟨f,nat⟩) { C[h] → h | D[_] → ✂ } }

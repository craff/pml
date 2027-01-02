// A condition on a unification variable was forgotten, and the two types were said to be equal.
include lib.nat
type one⟨a⟩ = ∀p q∈a, p ≡ q
val h : ∀x∈nat, one⟨x∈nat⟩ = fun x p q { qed }
val use2 : ∀a, (nat ⇒ one⟨a⟩) ⇒ ∀x y∈a, x ≡ y = fun f x y { use f 0 x y; qed }
val g : ∀Q:ο→ο, (∀a, (nat ⇒ Q⟨a⟩) ⇒ ∀x y∈a, x ≡ y) ⇒ (∀x∈nat, Q⟨x∈nat⟩) ⇒ 0 ≡ 1 = fun k h { k (fun x { h x }) 0 1 }
val e : 0 ≡ 1 = g use2 h
val bad : ∀z:ο, z = use e; ✂

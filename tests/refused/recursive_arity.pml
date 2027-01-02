// A fixpoint with more arguments than the parameters of its body: the variances were the ones of other arguments.
include lib.nat
def t : ο→ο→ο = μ t:(ο→ο→ο), (a:ο ↦ μ u:(ο→ο), (b:ο ↦ [ C of b ⇒ a ]))
val w : ∀o:κ, t⟨nat^o,nat^o⟩ ⇒ t⟨nat^o,nat⟩ = fun x { x }
val i : ∀o:κ, {} ⇒ t⟨nat^o,nat^o⟩ = fun u { C[fun n { n }] }
val cast : ∀o:κ, nat ⇒ nat^o = fun n {
  let o such that _ : nat^o;
  case (w (i {} : t⟨nat^o,nat^o⟩) : t⟨nat^o,nat⟩) { C[f] → f n } }
val rec f : ∀o:κ, nat^o ⇒ 0 ≡ 1 = fun n {
  case n { Zero → f (cast 1) | S[p] →
    let o2 such that p : nat^o2;
    f (cast 1 : nat^o2) } }
val bad : ∀x:ο, x = use f 1; ✂

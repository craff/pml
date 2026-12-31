// [t] is not monotone: t^(o+1) is not its body with the size o.
include lib.nat
type rec t⟨b:ο⟩ = [ Z ; P of t⟨b⟩ ; F of t⟨b⟩ ⇒ b ]
val rec count : ∀o:κ, ∀b:ο, t^o⟨b⟩ ⇒ nat^o = fun s {
  case s { Z → 0 | P[p] → S[count p] | F[_] → 0 } }
val rec embed : ∀o:κ, ∀b:ο, nat^o ⇒ t^o⟨b⟩ = fun n {
  case n { Zero → Z | S[p] → P[embed p] } }
val c : ∀o:κ, {} ⇒ t^(o+ₒ1)⟨nat^o⟩ = fun u { F[fun s { count s }] }
val cast : ∀o:κ, nat^(o+ₒ1) ⇒ nat^o = fun n {
  let o such that _ : nat^o;
  let d : t^(o+ₒ1)⟨nat^o⟩ = c {};
  case (d : t^(o+ₒ2)⟨nat^o⟩) { Z → ✂ | P[_] → ✂ | F[f] → f (embed n : t^(o+ₒ1)⟨nat^o⟩) } }
val rec f : ∀o:κ, ∀n∈nat^o, (n ≡ 1) ⇒ 0 ≡ 1 = fun n h {
  case n { Zero → ✂ | S[p] →
    let o2 such that p : nat^o2;
    f (cast (S[p] : nat^(o2+ₒ1)) : nat^o2) {} } }
val bad : ∀x:ο, x = use f 1 {}; ✂

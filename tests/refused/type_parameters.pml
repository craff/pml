// The parameter [a] of [t] is at the left of an arrow. This function loops if it is accepted.
include lib.nat
type rec t⟨a:ο,b:ο⟩ = [ C of a ⇒ b ; D of t⟨a × a,b⟩ ]
val w : ∀o:κ, t⟨nat^o,nat^o⟩ ⇒ t⟨nat,nat^o⟩ = fun x { x }
val cast : ∀o:κ, nat ⇒ [ N ; Y of nat^o ] = fun n {
  let o such that _ : [ N ; Y of nat^o ];
  let c : t⟨nat^o,nat^o⟩ = C[fun x { x }];
  case w (c : t⟨nat^o,nat^o⟩) { C[f] → Y[f n] | D[_] → N } }
val rec f : ∀o:κ, nat^o ⇒ nat = fun n {
  case n { Zero → 0 | S[p] →
    let o2 such that p : nat^o2;
    case (cast n : [ N ; Y of nat^o2 ]) { N → 0 | Y[m] → f (m : nat^o2) } } }
val main : nat = f 1

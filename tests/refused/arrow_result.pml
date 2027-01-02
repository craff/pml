// The result of an arrow is covariant: [nat] is not included in [nat^o].
include lib.nat
type bot = ∀x:ο, x
val weak : ∀o:κ, (nat ⇒ nat) ⇒ (nat ⇒ nat^o) = fun f { f }
val rec f : ∀o:κ, nat^o ⇒ bot = fun n {
  case n { Zero → f (weak (fun x { x }) n) | S[p] →
    let o2 such that p : nat^o2;
    f (weak (fun x { x }) n : nat^o2) } }
val absurd : {} ⇒ bot = fun _ { f 1 }

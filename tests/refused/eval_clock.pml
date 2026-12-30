// The clock gives two different values to [try_eval u]: it cannot be replaced by them.
include lib.nat
type q⟨a:τ,b:τ⟩ = {} | a ≡ b
val rec eqn : nat ⇒ nat ⇒ bool = fun n m {
  case n { Zero → case m { Zero → true | S[_] → false }
         | S[p] → case m { Zero → false | S[q] → eqn p q } } }
val rec eqn_refl : ∀n∈nat, eqn n n ≡ true = fun n { case n { Zero → {} | S[p] → eqn_refl p } }
def u : τ = χ 5
val e : q⟨eqn u u, true⟩ = let n = u; use eqn_refl n; {}
val c : q⟨eqn (try_eval u) (try_eval u), false⟩ = {}
val d : q⟨eqn u u, false⟩ = c
val absurd : ∀x:ο, x = use e; use d; ✂

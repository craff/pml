include lib.nat
include lib.nat_proofs

// The search of a proof must not be done again for all the types of the arguments:
// the time would be exponential.
val f : ∀a b c d e∈nat, a + b ≤ c + d ⇒ b + c ≤ d + e ⇒ a ≤ e ⇒ {} =
  fun a b c d e h1 h2 h3 { {} }
val ¬ many_arguments : ∀a b c d e∈nat, a + b * c ≤ d + e ⇒ b * (d + e) ≤ c * a + e ⇒
    d * a + b ≤ c + e * a =
  fun a b c d e h1 h2 {
    f (b * (d + e)) (a + b * c) (c * a + e) (e * a + d) (a * d) {} {} {} }

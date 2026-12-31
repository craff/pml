// Short forms of the conditions.
include lib.nat
include lib.bool

// Several conditions, without parentheses.
type between⟨a:τ,b:τ⟩ = ∃n, n∈(nat | a ≤ n | n ≤ b)
val low : between⟨2,5⟩ = 3
type three⟨a:τ⟩ = {} | a ≤ 3 | 1 ≤ a | a ≡ 2
val _ : three⟨2⟩ = qed

// [¬ p] is [p ≡ false], and the operators bind more.
val rec not_less : ∀n∈nat, ¬ S[n] ≤ n = fun n { case n { 0 → qed | S[p] → use not_less p; qed } }
val swap : ∀a b∈bool, ¬ a ⇒ (¬ b ⇒ a ≡ b) = fun a b h k { qed }
val _ : ¬ (true && false) = qed
val _ : ¬ 4 ≤ 3 = show ¬ 3 ≤ 2; qed
type small = ∃n, n∈(nat | ¬ 10 ≤ n | n ≠ 3)

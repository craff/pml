include lib.bool
include lib.nat

// A proposition in parentheses, which may also be a term, is only parsed once.
val f : ∀m∈nat, ∀h∈(m ≤ 0), {} = fun m h { {} }
val g : ∀m n∈nat, (m ≤ n) ⇒ (leq m n) = fun m n h { qed }
val h : ∀b∈bool, ∀h∈(b), (((b))) = fun b h { qed }
val i : ∀m∈nat, (m ≡ m) = fun m { qed }
val j : ∀b∈bool, ((b ≡ true)) ⇒ (b && b) = fun b h { qed }
val k : ({}) = {}

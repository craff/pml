// The definition of [answer] in the type [is_answer] is another copy, read in another file.
include lib.nat
include tests.import.closed
include tests.import.alias
val same : is_answer⟨answer {}⟩ = {}
val next : ∀n∈nat, is_answer⟨n⟩ ⇒ S[n] ≡ S[answer {}] = fun n h { qed }

// The definition is opened in this proof only, and the other copy is in the hypothesis.
val opened : ∀n∈nat, is_answer⟨n⟩ ⇒ {} = fun n h { open answer; {} }

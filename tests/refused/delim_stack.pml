// A stack of outside, given by [let … such that].
include lib.nat
include lib.bool
type bot = ∀x:ο, x
type any = ∃b:ο, b
type st⟨k:σ⟩ = [A of {} ; B of (restore k 0)∈any]
def ii⟨k:σ⟩ : σ = k
val g : {} ⇒ bool = fun _ { delim { save k {
  let z : st⟨k⟩ = A[{}];
  check (delim { let j:σ such that z : st⟨j⟩; restore ii⟨j⟩ true }) for 3 } } }
val main : bool = if g {} { true } else { false }

// The same, in a total function that loops.
include lib.nat
include lib.bool
type bot = ∀x:ο, x
type any = ∃b:ο, b
type st⟨k:σ⟩ = [A of {} ; B of (restore k 0)∈any]
def ii⟨k:σ⟩ : σ = k
val rec w : {} ⇏ bot = fun x { w x }
val g : {} ⇒ bool = fun _ { delim { save k {
  let z : st⟨k⟩ = A[{}];
  check (delim { let j:σ such that z : st⟨j⟩; restore ii⟨j⟩ true }) for (w {}) } } }
val main : bool = if g {} { true } else { false }

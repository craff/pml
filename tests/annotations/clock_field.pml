// ERROR: a = b
include lib.nat
val c : nat ⇒? nat = fun x { let n : ∃n:ι, n∈nat | ψ⟨n⟩ ≡ x = χ x; n }
val r : { f : nat ⇒? nat } = { f = c }
val main : {} = let a = r.f 5; let b = r.f 5; show a ≡ b; {}

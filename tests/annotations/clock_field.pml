// ERROR: a = b
include lib.nat
val c : nat ⇒ꜝ nat = fun x { let n : ∃n:ι, n∈nat | ψ⟨n⟩ ≡ x = χ x; n }
val r : { f : nat ⇒ꜝ nat } = { f = c }
val main : {} = let a = r.f 5; let b = r.f 5; show a ≡ b; {}

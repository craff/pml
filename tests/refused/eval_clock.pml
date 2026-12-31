// The clock gives two different values to [try_eval u]: it can not be replaced by them.
include lib.nat
type q⟨a:τ,b:τ⟩ = {} | a ≡ b
def u : τ = χ 5
val a : q⟨try_eval u, 0⟩ = {}
val b : q⟨try_eval u, 1⟩ = {}
val c : q⟨u, 0⟩ = a
val d : q⟨u, 1⟩ = b
val absurd : ∀x:ο, x = use c; use d; ✂

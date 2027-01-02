// In a type, nobody verifies that [true] and [false] are equal.
include lib.bool
type q⟨t:τ⟩ = {} | t ≡ true
val lem1 : q⟨(check true for false)⟩ = {}
val lem2 : q⟨false⟩ = lem1
val absurd : ∀x:ο, x = let _ = lem2; ✂

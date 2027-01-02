// The search of proofs names [c 3], which may loop: it is not executed, so it proves nothing.
include lib.nat
include lib.bool
val neg : bool ⇒ bool = fun b { if b { false } else { true } }
val lem : ∀w∈bool, ∀c∈(nat ⇏ (bool | w ≡ true)), ({} | neg (c 3) ≡ neg (c 4)) ⇏ ({} | w ≡ true) = fun w c e { {} }

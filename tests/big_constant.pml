// The time to check a constant is proportional to its size.
include lib.nat

val big : nat = 5000

// The values that contain themselves are still refused.

val direct : ∀x∈nat, x ≡ S[x] ⇒ ∀a, a = fun x h { ✂ }
val deeper : ∀x∈nat, x ≡ S[S[S[x]]] ⇒ ∀a, a = fun x h { ✂ }
val crossed : ∀x y∈nat, x ≡ S[y] ⇒ y ≡ S[x] ⇒ ∀a, a = fun x y h1 h2 { ✂ }
val late : ∀x y z∈nat, x ≡ S[y] ⇒ z ≡ S[x] ⇒ y ≡ z ⇒ ∀a, a = fun x y z h1 h2 h3 { ✂ }

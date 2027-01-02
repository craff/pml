include lib.nat

// a lazy value is a function on the unit
val apply : ({} ⇒ nat) ⇒ nat = fun k { k {} }
val one : nat = apply (lazy { 1 })
val one_correct : one ≡ 1 = qed

val direct : {} ⇒ nat = lazy { 1 }
val direct_correct : direct {} ≡ 1 = qed

// [k (lazy { 0 })] and [force x] have the same nodes
val give : ((lazy⟨nat⟩) ⇒ nat) ⇒ nat = fun k { k (lazy { 0 }) }
val zero : nat = give (fun x { force x })
val zero_correct : zero ≡ 0 = qed

val same : ∀x∈lazy⟨nat⟩, force x ≡ (x : {} ⇒ nat) {} = fun x { qed }

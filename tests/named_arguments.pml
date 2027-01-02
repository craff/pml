include lib.nat
// What the type of an argument says is known, at any depth in the call,
// without the search of [auto].

val any : ∀a∈nat, a ≡ a = fun a { qed }
val rec add_zero : ∀x∈nat, {n∈nat | x + 0 ≡ x} = fun x { case x { 0 → 0 | S[p] → let n = add_zero p; n } }

val direct : ∀x∈nat, x + 0 ≡ x = fun x { set auto 0 0; use any (add_zero x); qed }
val nested : ∀x∈nat, x + 0 ≡ x = fun x { set auto 0 0; use any (succ (succ (add_zero x))); qed }

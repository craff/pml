include lib.nat
include lib.bool
include lib.list

// Tree of parallel computations.
val rec leaves : nat ⇒ nat = fun n {
  case n {
    0    → 1
    S[p] →
      let a = parallel { leaves p };
      let b = leaves p;
      b + force a
  }
}

// The type of parallel values is included in the type of lazy values.
val get : ∀a, (lazy⟨a⟩) ⇒ a = fun x { force x }
val both : ∀a b, (parallel⟨a⟩) ⇒ (parallel⟨b⟩) ⇒ a × b = fun x y { (get x, force y) }

// They are equivalent.
val same : ∀n∈nat, (parallel { leaves n }) ≡ (lazy { leaves n }) = fun n { {} }

val rec map : ∀a b, (a ⇒ b) ⇒ list⟨a⟩ ⇒ list⟨parallel⟨b⟩⟩ = fun f l {
  case l { [] → [] | x::l → (parallel { f x }) :: map f l }
}
val rec sum : list⟨lazy⟨nat⟩⟩ ⇒ nat = fun l {
  case l { [] → 0 | x::l → force x + sum l }
}

val main : {} =
  println_nat (leaves 7);
  let (a, b) = both (parallel { leaves 3 }) (parallel { leaves 4 });
  println_nat a; println_nat b;
  println_nat (sum (map leaves (1 :: 2 :: 3 :: 4 :: 5 :: [])))

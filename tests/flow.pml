include lib.nat

// To test the flow graph of functions, use the option --check-flow.

// Polymorphism, higher order and partial application.
val id : ∀a, a ⇒ a = fun x { x }
val twice : ∀a, (a ⇒ a) ⇒ a ⇒ a = fun f x { f (f x) }
val add3 : nat ⇒ nat ⇒ nat ⇒ nat = fun x y z { x + y + z }
val t1 : nat = twice (id (add3 1 2)) 3
val t2 : nat = twice twice (fun x { S[x] }) 0

// Functions in data structures.
type fs = { f : nat ⇒ nat; g : [ F of nat ⇒ nat ; N ] }
val app_fs : fs ⇒ nat ⇒ nat = fun r x {
  case r.g { F[h] → h (r.f x) | N → r.f x }
}
val t3 : nat = app_fs { f = fun x { S[x] }, g = F[fun y { y + 1 }] } 0

// Functions given to a continuation.
val pick : ∀a, (a ⇒ a) ⇒ (a ⇒ a) → a ⇒ a = fun f g { save k { restore k g } }
val t4 : nat = delim { pick (fun x { S[x] }) (fun y { y + 2 }) 0 }

// The type is proved for f, but g is called.
val swap : ∀f∈nat⇒nat, ∀g∈((nat ⇒ nat) | f ≡ g), nat ⇒ nat =
  fun f g { check f for g }
val t5 : nat = swap (fun x { S[x] }) (fun y { S[y] }) 0

// The recursive function is only evaluated, and it is used with two types.
val t6 : {} =
  check {} for ((fix k { fun n x { case n {
    Zero → (fun z { {} }) (x.f 0)
    S[m] → case m {
      Zero → k Zero { h = 2, f = fun y { S[y] } }
      S[_] → k S[Zero] 3
    }
  } } }) S[S[Zero]] {})

// Nested recursive type.
type rec tree⟨a⟩ = [ Leaf of a ; Node of tree⟨a × a⟩ ]
val first : (nat ⇒ nat) ⇒ tree⟨nat ⇒ nat⟩ ⇒ nat ⇒ nat = fun d t {
  case t { Leaf[f] → f | Node[t] → case t { Leaf[c] → c.1 | Node[_] → d } }
}
val same : ∀x∈tree⟨nat ⇒ nat⟩, ∀y∈(tree⟨nat ⇒ nat⟩ | x ≡ y), tree⟨nat ⇒ nat⟩ =
  fun x y { check x for y }
val leaf : tree⟨nat ⇒ nat⟩ = Node[Leaf[(fun x { S[x] }, fun x { x })]]
val t7 : nat = first (fun x { x }) (same leaf leaf) 0

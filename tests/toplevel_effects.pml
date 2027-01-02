include lib.nat

// A definition cannot loop, nor use a continuation that it does not delimit. The
// functions can, but then the definitions cannot call them.
val rec loop : nat ⇏ nat = fun n { loop n }
val exit : ∀a, (a → ∀x,x) → a → nat = fun k x { k x }

val rec ¬ bad : nat ⇒ nat = fun n { bad n }
val rec ¬ bad : nat → nat = fun n { bad n }
val ¬ call : nat = loop 0
val ¬ call : nat = delim { loop 0 }
val ¬ call : nat = (fun f { f 0 }) loop

// The call can be delayed, but then nothing can force it.
val delayed : {} ⇏ nat = fun _ { loop 0 }
val ¬ call : nat = delayed {}
val late : lazy⟨nat⟩ = lazy { loop 0 }
val ¬ call : nat = force late
val ¬ call : nat = force (lazy { loop 0 })
val ¬ call : {f : nat ⇒ nat} = {f = loop}

// With continuations.
val ¬ call : nat = save k { restore k 1 }
val call : nat = delim { save k { restore k 1 } }
val ¬ call : nat → nat = save k { fun x { restore k (fun y { y }) } }

// A total function cannot use a continuation: [em] would keep the continuation of its
// own definition.
type neg⟨a⟩ = a → ∀x,x
type either⟨a,b⟩ = [InL of a ; InR of b]
val ¬ excl_mid : ∀a, {} ⇒ either⟨a, neg⟨a⟩⟩ =
  fun _ { save k { InR[fun x { restore k InL[x] }] } }
val excl_mid : ∀a, {} → either⟨a, neg⟨a⟩⟩ =
  fun _ { save k { InR[fun x { restore k InL[x] }] } }
val ¬ em : either⟨nat, neg⟨nat⟩⟩ = excl_mid {}
val three : nat = delim { case excl_mid {} { InL[n] → n | InR[f] → f 3 } }

// Words that are commands at some places only: elsewhere they are names.
include lib.nat
include lib.bool
include lib.list

type door = { open : bool ; close : nat ; set : nat ; from : nat ; for : bool }
val entry : door = { open = true, close = 1, set = 2, from = 3, for = false }
val swap : door ⇒ door = fun d { { d with open = d.for, for = d.open } }
val sum : door ⇒ nat = fun set { set.close + set.set + set.from }
val from : nat ⇒ nat ⇒ nat = fun of to { of + to }
val choose : nat ⇒ nat ⇒ bool ⇒ nat = fun then such open { if open { then } else { such } }
val pair : nat ⇒ nat × nat = fun set { let close = S[set]; let sort = (close, set); sort }
val that : list⟨nat⟩ ⇒ list⟨nat⟩ = fun infix { infix }
val _ : sum entry ≡ 6 = qed

// The commands do not change.
close sum
val _ : ∀n∈nat, from 0 n ≡ n = fun n { set auto 1 1; close swap; open sum; qed }
open sum
val half : ∀t∈nat, t ≡ from 0 t = fun t { check {} for qed }

include lib.bool
include lib.nat
include lib.list

// Several threads use the axiom of choice: they must not have the same numbers.
val number : nat ⇒? nat = fun x { let n : ∃n, n∈nat | ψ⟨n⟩ ≡ x = χ x; n }

val rec numbers : nat ⇒ nat ⇒? list⟨nat⟩ = fun x k {
  case k { 0 → [] | S[k] → let n = number x; n :: numbers x k }
}
val rec tasks : nat ⇒ list⟨parallel?⟨list⟨nat⟩⟩⟩ = fun k {
  case k { 0 → [] | S[k] → (parallel { numbers k 10 }) :: tasks k }
}

val rec mem : nat ⇒ list⟨nat⟩ ⇒ bool = fun n l {
  case l { [] → false | m::l → if eq n m { true } else { mem n l } }
}
val rec found : nat ⇒ list⟨parallel?⟨list⟨nat⟩⟩⟩ ⇒? bool = fun n l {
  case l { [] → false | m::l → if mem n (force m) { true } else { found n l } }
}
// All the numbers smaller than [k] are in the results.
val rec all : nat ⇒ list⟨parallel?⟨list⟨nat⟩⟩⟩ ⇒? bool = fun k l {
  case k { 0 → true | S[k] → if found k l { all k l } else { false } }
}

val main : {} = if all 200 (tasks 20) { print "ok\n" } else { print "error\n" }

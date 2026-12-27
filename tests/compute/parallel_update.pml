include lib.nat
include lib.list
include tests.compute.update

// Each task has its own records, and writes in them.
val rec start : nat ⇒ list⟨parallel⟨nat⟩⟩ = fun n {
  case n { 0 → [] | S[p] → (parallel { test n }) :: start p }
}
val rec total : list⟨parallel⟨nat⟩⟩ ⇒ nat ⇒ nat = fun l acc {
  case l { [] → acc | x::l → total l ((force x + acc) % 23) }
}
close test start total
val main : {} = println_nat (total (start 8) 0)

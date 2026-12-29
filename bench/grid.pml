// A grid of parallel values: each one needs the one on its left, and the one above.
include lib.nat
include lib.bool
include lib.list

type task = parallel⟨nat⟩

val rec slow : nat ⇒ nat = fun n {
  case n { 0 → 1 | S[p] → (slow p + slow p) % 7 }
}
close slow
val rec row : task ⇒ list⟨task⟩ ⇒ list⟨task⟩ = fun left above {
  case above {
    []   → []
    x::l →
      let y = parallel { (slow 15 + force left + force x) % 7 };
      y :: row y l
  }
}
val rec grid : nat ⇒ list⟨task⟩ ⇒ list⟨task⟩ = fun n l {
  case n { 0 → l | S[p] → grid p (row (parallel { n % 7 }) l) }
}
val rec first : nat ⇒ list⟨task⟩ = fun n {
  case n { 0 → [] | S[p] → (parallel { n % 7 }) :: first p }
}
val rec sum : list⟨task⟩ ⇒ nat ⇒ nat = fun l acc {
  case l { [] → acc | x::l → sum l ((force x + acc) % 7) }
}
close grid first sum
val main : {} = println_nat (sum (grid 30 (first 30)) 0)

// A sum over a binary tree of additions of unary integers, where the branches are
// computed in parallel down to a given depth.
include lib.nat
include lib.bool

val rec down : nat ⇒ nat ⇒ nat = fun n acc {
  case n { 0 → acc | S[p] → down p (S[acc]) }
}
val rec leaves : nat ⇒ nat = fun n {
  case n { 0 → 1 | S[p] → down (leaves p) (leaves p) }
}
val rec size7 : nat ⇒ nat = fun n { n % 7 }
// the result is kept small
val rec seq : nat ⇒ nat = fun n {
  case n { 0 → size7 (leaves 10) | S[p] → down (seq p) (seq p) }
}
val rec par : nat ⇒ nat ⇒ nat = fun d n {
  case d {
    0    → seq n
    S[d] → case n {
      0    → seq n
      S[p] →
        let a = parallel { par d p };
        let b = par d p;
        down (force a) b
    }
  }
}
close leaves seq par
val main : {} = println_nat (size7 (par 6 17))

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
// The result is kept small. The compiler does not know [m]: it would compute the leaves.
val rec seq : nat ⇒ nat ⇒ nat = fun m n {
  case n { 0 → size7 (leaves m) | S[p] → down (seq m p) (seq m p) }
}
val rec par : nat ⇒ nat ⇒ nat ⇒ nat = fun m d n {
  case d {
    0    → seq m n
    S[d] → case n {
      0    → seq m n
      S[p] →
        let a = parallel { par m d p };
        let b = par m d p;
        down (force a) b
    }
  }
}
close leaves seq par
val main : {} = println_nat (size7 (par 10 6 17))

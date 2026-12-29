// Tail calls between functions with few and many arguments, under other calls: the
// address of the return address changes during the execution.
include lib.nat
include lib.list

val rec down : nat ⇒ nat ⇒ nat = fun n x {
  case n { 0 → x | S[p] → S[down p x] }
}
val seven : nat ⇒ nat ⇒ nat ⇒ nat ⇒ nat ⇒ nat ⇒ nat ⇒ nat ⇒ nat ⇒ nat =
  fun a b c d e f g h i { a + (b + (c + (d + (e + (f + (g + (h + i))))))) }

val rec few : nat ⇒ nat ⇒ nat = fun n x {
  case n {
    0    → x
    S[p] →
      let y = down 3 x;
      case p {
        0    → y
        S[q] →
          let z = down 2 1;
          seven (few q z) 1 x z y 1 z 2 (down 1 y)
      }
  }
}
val rec chain : nat ⇒ nat ⇒ nat ⇒ nat ⇒ nat ⇒ nat ⇒ nat ⇒ nat ⇒ nat =
  fun n a b c d e f g {
    case n {
      0    → seven a b c d e f g 0 0
      S[p] →
        case p {
          0    → down a (b + g)
          S[q] → chain q b c d e f g (down 1 a)
        }
    }
  }
val rec nested : nat ⇒ nat ⇒ nat = fun n x {
  case n {
    0    → few 4 x
    S[p] → let r = nested p (S[x]); chain (S[n]) r 1 n x 2 1 n % 50
  }
}
close down seven few chain nested
val main : {} = println_nat (nested 30 1)

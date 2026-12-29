// 2^20 insertions in a 2-3 tree with at most 2^14 keys, which are lists of 14 bits
// produced by a shift register.
include lib.nat
include lib.bool
include lib.comparison
include lib.list
val plus : nat ⇒ nat ⇒ nat = fun n m { n + m }
include tests.tree23

type key = list⟨bool⟩

val rec cmp_key : key ⇒ key ⇒ cmp = fun k l {
  case k {
    []    → Eq
    b::k' →
      case l {
        []    → Eq
        c::l' → if b { if c { cmp_key k' l' } else { Gr } }
                else { if c { Ls } else { cmp_key k' l' } }
      }
  }
}

// next state of the register
val rec bit : nat ⇒ key ⇒ bool = fun n k {
  case k { [] → false | b::k → case n { 0 → b | S[n] → bit n k } }
}
val rec snoc : key ⇒ bool ⇒ key = fun k b {
  case k { [] → b :: [] | c::k → c :: snoc k b }
}
val next : key ⇒ key = fun k {
  case k {
    []   → []
    b::l → snoc l (xor b (xor (bit 2 l) (xor (bit 4 l) (bit 9 l))))
  }
}

val rec pow2 : ∀a, nat ⇒ (a ⇒ a) ⇒ a ⇒ a = fun n f x {
  case n { 0 → f x | S[p] → pow2 p f (pow2 p f x) }
}
type state = { key : key ; tree : tree23⟨key⟩ }
val step : state ⇒ state = fun s {
  { key = next s.key, tree = add cmp_key s.key s.tree }
}
val rec start : nat ⇒ key = fun n { case n { 0 → [] | S[n] → true :: start n } }

val rec size : ∀a, tree23⟨a⟩ ⇒ nat = fun t {
  case t {
    E     → 0
    N2[c] → S[plus (size c.l) (size c.r)]
    N3[c] → S[S[plus (size c.l) (plus (size c.m) (size c.r))]]
  }
}
close pow2 step start size
val main : {} =
  let s = pow2 20 step { key = start 14, tree = E };
  println_nat (size s.tree % 7)

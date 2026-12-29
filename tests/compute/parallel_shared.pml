include lib.nat
include lib.bool
include lib.list
include lib.either
include lib.stream
val smap : ∀a b, (a ⇒ b) ⇒ stream⟨a⟩ ⇒ stream⟨b⟩ = map

// Several threads read the same lazy values.
val rec total : nat ⇒ stream⟨nat⟩ ⇒ nat = fun n s {
  case n { 0 → 0 | S[p] → let c = get s; (c.1 + total p c.2) % 7 }
}
val rec tree : nat ⇒ stream⟨nat⟩ ⇒ nat = fun n s {
  case n {
    0    → total 60 s
    S[p] →
      let a = parallel { tree p s };
      let b = tree p s;
      (force a + b) % 7
  }
}

// Parallel values that create other ones, with continuations.
val rec map : ∀a b, (a ⇒ b) ⇒ list⟨a⟩ ⇒ list⟨parallel⟨b⟩⟩ = fun f l {
  case l { [] → [] | x::l → (parallel { f x }) :: map f l }
}
val rec sum : list⟨parallel⟨nat⟩⟩ ⇒ nat = fun l {
  case l { [] → 0 | x::l → (force x + sum l) % 7 }
}
val twice : nat ⇒ nat = fun n {
  delim {
    let f : either⟨nat → nat, nat⟩ = save k { InL[fun x { restore k InR[x] }] };
    case f { InL[g] → g n | InR[x] → x + 1 }
  }
}
val rec nested : nat ⇒ nat ⇒ nat = fun d n {
  case d {
    0    → twice n
    S[d] →
      let l : list⟨nat⟩ = n :: 1 :: 2 :: 3 :: [];
      sum (map (fun (x:nat) { nested d x }) l)
  }
}

val main : {} =
  println_nat (tree 5 (smap (fun n { n % 5 }) naturals));
  println_nat (nested 4 2)

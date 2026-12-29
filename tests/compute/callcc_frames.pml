include lib.nat
include lib.list
include lib.either

// A continuation is restored while young values are used below its delim.
val rec upto : nat ⇒ list⟨nat⟩ = fun n { case n { 0 → [] | S[p] → n :: upto p } }
val rec sum_list : list⟨nat⟩ ⇒ nat = fun l { case l { [] → 0 | x::l → x + sum_list l } }
val rec work : nat ⇒ nat ⇒ nat = fun n acc { case n { 0 → acc | S[p] → work p (sum_list (upto 5) % 7) } }

val inner : nat ⇒ nat → nat = fun a n {
  let f : either⟨nat → nat, nat⟩ = save k { InL[fun x { let y = work 5 x; restore k InR[y] }] };
  case f {
    InL[g] → g n
    InR[x] → let y = work 5 x; y + x
  }
}
val twice : nat ⇒ nat ⇒ nat = fun a n {
  delim { let r = inner a n; r + a }
}
val a : nat = 3
val rec loop : nat ⇒ nat ⇒ nat = fun n acc {
  case n {
    0    → acc
    S[p] →
      let l = upto 6;
      let r = twice a n;
      loop p ((sum_list l + r + acc) % 11)
  }
}
close inner twice loop work
val main : {} = println_nat (loop 20 0)

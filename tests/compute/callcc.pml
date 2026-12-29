include lib.nat
include lib.option
include lib.list
include lib.either
include tests.exception
include tests.compute.print

val l : list⟨nat⟩ = 1 :: 5 :: 3 :: []
val gt3 : nat ⇒ bool = fun x { gt x 3 }

val t1 : {} = print_o (find_opt gt3 l)
val t2 : {} = print_o (find_opt gt3 (1 :: 2 :: []))
val t3 : {} = print_o (find2 gt3 ((1 :: []) :: (2 :: 4 :: []) :: []))

// The continuation is used twice: the first time to come back with a function.
val twice : nat ⇒ nat = fun n {
  delim {
    let f : either⟨nat → nat, nat⟩ = save k { InL[fun x { restore k InR[x] }] };
    case f { InL[g] → g n | InR[x] → x + 1 }
  }
}
val t4 : {} = println_nat (twice 3)

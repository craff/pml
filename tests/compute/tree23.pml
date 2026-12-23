include lib.nat
include lib.bool
include lib.comparison
include lib.list
include tests.tree23
include tests.compute.print

val cmp_nat : nat ⇒ nat ⇒ cmp = fun n m {
  case compare n m { Ls → Ls | Eq → Eq | Gr → Gr }
}

val rec of_list : list⟨nat⟩ ⇒ tree23⟨nat⟩ = fun l {
  case l { [] → E | x::l → add cmp_nat x (of_list l) }
}

val t : tree23⟨nat⟩ = of_list (5 :: 2 :: 7 :: 1 :: 3 :: 6 :: [])
val t1 : {} = print_b (mem cmp_nat 3 t)
val t2 : {} = print_b (mem cmp_nat 4 t)

include lib.nat
include lib.list
include lib.order
include lib.list_insert_sort
include tests.compute.print

val l : list⟨nat⟩ = 3 :: 1 :: 4 :: 1 :: 5 :: []

val t1 : {} = print_l (isort nat_order l)
val t2 : {} = print_l (isort nat_rev_order l)
val t3 : {} = print_l (other_isort nat_order l)

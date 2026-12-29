include lib.int

val nl : {} ⇒ {} = fun _ { print "\n" }

val t1 : {} = print_int (3 - 5); nl {}
val t2 : {} = print_int ((2 - 5) * (1 - 3)); nl {}
val t3 : {} = print_int (opp (dbl 4)); nl {}

include lib.bool
include tests.compute.print

val t4 : {} = print_b (even (3 - 7))
val t5 : {} = print_b (and (le (1 - 2) 1) (gt 1 (1 - 2)))
val t6 : {} = print_b (or (lt 2 1) (ge 1 2))

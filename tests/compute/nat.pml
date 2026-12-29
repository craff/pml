include lib.nat
include lib.bool
include tests.compute.print

val t1 : {} = println_nat (full_pred 0 + pred 5)
val t2 : {} = println_nat (3 * 4 - 5)
val t3 : {} = println_nat (2 ** 5)
val t4 : {} = println_nat (fact 5)
val t5 : {} = println_nat (ack 2 3)
val t6 : {} = println_nat (min 3 4 + max 3 4)
val t7 : {} = println_nat (17 / 5)
val t8 : {} = println_nat (17 % 5)
val t9 : {} = println_nat (gcd 12 18)
val t10 : {} = println_nat (div2 11)
val t11 : {} = print_b (and (and (leq 3 4) (lt 3 4)) (not (or (geq 3 4) (gt 3 4))))
val t12 : {} = print_b (and (is_zero 0) (neq 1 2))

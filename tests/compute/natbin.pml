// The function fact uses "check u for t".
include tests.natbin

val b3 : natbin = succ_b (succ_b b1)
val b5 : natbin = succ_b (succ_b b3)
val t1 : {} = println_nat (add b3 b5)
val t2 : {} = println_nat (mul b3 b5)
val t3 : {} = println_nat (fact b3)

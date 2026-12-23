// Factorials with binary integers.
include tests.natbin
// otherwise, the type checker computes the factorials
close fact

val test1 : {} = print "fact(10) = "; println_nat (fact 10)
val test2 : {} = print "fact(20) = "; println_nat (fact 20)
val test3 : {} = print "fact(30) = "; println_nat (fact 30)
val test4 : {} = print "fact(50) = "; println_nat (fact 50)
val test5 : {} = print "fact(100) = "; println_nat (fact 100)
val test6 : {} = print "fact(1000) = "; println_nat (fact 1000)

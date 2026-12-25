include lib.nat
include lib.list
include tests.sales

val pen : product = { id = 1, price = 2 }
val book : product = { id = 2, price = 5 }
val o : order = add_order pen 1 (add_order book 2 (add_order pen 3 []))
val t1 : {} = println_nat (price o)
val t2 : {} = println_nat (length o)

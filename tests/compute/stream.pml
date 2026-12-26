include lib.nat
include lib.list
include lib.stream
include tests.compute.print

val squares : stream⟨nat⟩ = map (fun x { x * x }) naturals
val t1 : {} = print_l (takes 4 squares)
val t2 : {} = println_nat (nth 3 (tail squares))
val ones : stream⟨nat⟩ = repeat 1
val seven : nat = 7
val t3 : {} = print_l (takes 2 (cons seven ones))

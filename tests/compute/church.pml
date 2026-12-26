include lib.nat
include tests.church_data

val t1 : {} = println_nat (fst (couple 1 2) + snd (couple 3 4))
val t2 : {} = println_nat (prj3_2 (triple 1 2 3))
val t3 : {} = println_nat (match (inl 1) (fun x { x + 1 }) (fun x { x * 5 }))
val t4 : {} = println_nat (match (inr 1) (fun x { x + 1 }) (fun x { x * 5 }))

// ERROR: The flow of the values is unknown
// Nobody types the program that is executed: [i] is used with two types.
include lib.nat
val g : nat ⇒ nat = fun x { check x for { let i = fun x { x }; let y = i x; (i (fun z { z })) x } }
val main : {} = println_nat (g 3)

// Calls of functions from other files that print, inside functions that do not.
include lib.nat
include lib.list
include tests.compute.print

val show_nat : nat ⇒ {} = fun n { print_nat n }
val _ : {} = show_nat 2; print "\n"
val rec show_all : list⟨nat⟩ ⇒ {} = fun l {
  case l { [] → {} | x::l → let _ = show_nat x; print_b true; show_all l } }
val twice : (nat ⇒ {}) ⇒ nat ⇒ {} = fun f n { f n; f n }
val both : nat ⇒ {} = fun n { twice show_nat n }
val _ : {} = show_all (1 :: 2 :: []); both 3; print "\n"
val hidden : nat ⇒ nat = fun n { let _ = print_nat n; S[n] }
val add_one : nat ⇒ nat = fun n { hidden n }
val _ : {} = let _ = add_one 1; print "\n"

// Printing functions for the other tests.
include lib.nat
include lib.bool
include lib.option
include lib.list

val print_l : list⟨nat⟩ ⇒ {} = fun l { delim { println_list print_nat l } }
val print_b : bool ⇒ {} = fun b { delim { println_bool b } }
val print_o : option⟨nat⟩ ⇒ {} = fun o {
  case o { None → print "None\n" | Some[x] → print "Some "; println_nat x }
}

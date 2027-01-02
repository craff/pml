// In a delim, [check] may use types that are not pure for its own variables.
include lib.nat
include lib.bool
val r : {} ⇒ nat = fun u { delim { check (fun x { case x { K[y] → K[y] } }) : [K of nat ⇒ nat] ⊂ [K of nat → nat];
  save k { let f : nat → nat = succ; f (restore k 3) } } }

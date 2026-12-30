// ERROR: no update, the new value is not built here
include lib.nat
type r = { a : nat; b : nat }
val build : r ⇒ r = fun x { { a = S[x.a], b = 0 } }
val main : {} =
  let x : r = { a = 1, b = 2 };
  let y = update x (build x);
  print_nat y.a; print_nat y.b

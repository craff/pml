// A continuation that allocates, called by a function that does not.
include lib.nat
include lib.list
val rec sum : list⟨nat⟩ ⇒ nat = fun l { case l { [] → 0 | x::l → x + sum l } }
val _ : {} =
  let n : nat = delim { save k { restore k 1 } };
  println_nat (sum (S[n] :: S[S[n]] :: []))

// Many traversals of a list of booleans and comparisons of unary integers:
// almost no allocation.
include lib.nat
include lib.bool
include lib.list

// f applied 2^n times
val rec pow2 : ∀a, nat ⇒ (a ⇒ a) ⇒ a ⇒ a = fun n f x {
  case n { 0 → f x | S[p] → pow2 p f (pow2 p f x) }
}
val parity : list⟨bool⟩ ⇒ bool ⇒ bool = fun l b { fold_left xor b l }
val rec double : nat ⇒ nat ⇒ nat = fun n m {
  case n { 0 → m | S[p] → double p (m + m) }
}
close pow2 parity double leq
val main : {} =
  let l : list⟨bool⟩ = pow2 12 (fun l { true :: false :: l }) (true :: []);
  let n : nat = double 12 1;
  let m : nat = double 12 1;
  let b = pow2 14 (fun b { if leq n m { parity l b } else { b } }) (true : bool);
  if b { print "true\n" } else { print "false\n" }

// All the lists of booleans of a given length, with map, append and fold.
include lib.nat
include lib.bool
include lib.list

val rec all : nat ⇒ list⟨list⟨bool⟩⟩ = fun n {
  case n {
    0    → [] :: []
    S[p] → let l = all p;
           map (fun x { true::x }) l @ map (fun x { false::x }) l
  }
}
close all
val parity : list⟨bool⟩ ⇒ bool = fold_left xor false
val main : {} =
  let b = fold_left (fun acc l { xor acc (parity l) }) true (all 20);
  if b { print "true\n" } else { print "false\n" }

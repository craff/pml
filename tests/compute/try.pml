// try … with …, and the reason of the error in patterns.
include lib.bool
include lib.nat
include lib.list
include lib.error
include tests.compute.print

type error = [ Negative of nat ; Empty ; Twice of nat × nat ]
val rec last : list⟨nat⟩ ⇒ neg⟨error⟩ → nat = fun l fail {
  case l { [] → fail Empty | x :: [] → x | x :: y :: l → if eq x y { fail Twice[(x, S[y])] } else { last (y :: l) fail } }
}
val minus_fail : nat ⇒ nat ⇒ neg⟨error⟩ → nat = fun a b fail { if b ≤ a { a - b } else { fail Negative[b - a] } }
val test : list⟨nat⟩ ⇒ nat ⇒ nat = fun l n {
  try fail { minus_fail (last l fail) n fail } with {
    Negative[S[S[p]]] → 100 + p
    Negative[_]       → 50
    Twice[(_, y)]     → 20 + y
    Empty             → 10
  }
}
val main : {} =
  println_nat (test (3 :: 5 :: []) 2); println_nat (test (3 :: 5 :: []) 8); println_nat (test (3 :: 5 :: []) 6);
  println_nat (test (1 :: 4 :: 4 :: []) 0); println_nat (test [] 1);
  // the inner error goes to the outer one
  println_nat (try out { (try fail { case last (7 :: []) fail { 0 → fail Empty | _ → out Empty } } with _ { 1 }) + 1 } with _ { 2 })

// A line which is chosen by several branches, whose term contains functions, records, and tasks.
include lib.nat
include lib.bool
include lib.list
include lib.option
include tests.compute.print

type three = [ A of nat ; B of nat ; C ]
val rec sum : list⟨nat⟩ ⇒ nat = fun l { case l { x :: y :: l → x + y + sum l | x :: [] → x | [] → 0 } }
val number : three ⇒ nat = fun a { case a { A[n] → n | B[n] → S[n] | C → 0 } }
val run : three ⇒ three ⇒ option⟨list⟨nat⟩⟩ ⇒ nat = fun a b o {
  case (a, b, o) {
    (A[x], B[y], Some[z :: l])   → x + y + z + sum l
    (B[x], _, Some[l])           → let f : nat ⇒ list⟨nat⟩ = fun n { n :: x :: l }; sum (f 1) + sum (f 2)
    (_, C, None)                 → 40
    (a, b, o)                    →
      let g : nat ⇒ nat = fun u { u + number a };
      let t = parallel { sum (g 0 :: g 5 :: []) };
      force t + g (number b)
  }
}
val l : list⟨nat⟩ = 1 :: 2 :: 3 :: []
val main : {} =
  println_nat (run A[1] B[2] Some[l]); println_nat (run B[4] C Some[l]); println_nat (run B[4] C None);
  println_nat (run A[1] C None); println_nat (run A[3] B[2] Some[[]]); println_nat (run A[3] A[2] None);
  println_nat (run C B[0] None); println_nat (run C C Some[l]); println_nat (run A[1] C Some[l])

// try … with … finally …: the end is always executed, and only once, even for an error of an outer try.
include lib.bool
include lib.nat
include lib.error
include tests.compute.print

val step : nat ⇒ {} = fun n { print "<"; print_nat n; print ">" }

val test : nat ⇒ nat = fun n {
  try fail1 {
    let r = try fail2 {
      try fail3 { case n { 0 → fail1 1 | S[p] → case p { 0 → fail2 2 | S[p] → case p { 0 → fail3 3 | S[_] → n } } } }
      with x { x + 30 }
      finally { step 3 }
    } with x { x + 20 }
    finally { step 2 };
    r + 100
  } with x { x + 10 }
  finally { step 1 }
}

// The same name for both, and an error in what replaces the result.
val again : nat ⇒ nat = fun n {
  try fail {
    try fail { case n { 0 → fail 1 | S[_] → n } } with x { (fail (x + 1) : nat) } finally { step 2 }
  } with x { x + 10 }
  finally { step 1 }
}

// A function inside [try] has its own errors.
val twice : nat ⇒ nat = fun n {
  try fail {
    let f : nat ⇒ nat = fun m { try fail { case m { 0 → fail 1 | S[_] → m } } with x { x + 20 } finally { step 2 } };
    let a = f n; if a ≤ 5 { a } else { fail a }
  } with x { x + 100 }
  finally { step 1 }
}

val main : {} =
  println_nat (test 0); println_nat (test 1); println_nat (test 2); println_nat (test 3);
  println_nat (again 0); println_nat (again 4);
  println_nat (twice 0); println_nat (twice 5)

// The body of [save] is executed once, so it can change [t] in place, even if the continuation is called later.
include lib.nat
type cell = { a : nat ; b : nat }
type res = [ First of nat → ∀x:ο, x ; Second of nat ]
val change : nat → nat = fun n {
  let t : cell = { a = n, b = n };
  let r : res = save k {
    let u : cell = update t { a = t.a + 1, b = t.b };
    let m = u.a + u.b; First[fun p { restore k Second[m + p] }] };
  case r { First[f] → f n | Second[m] → m } }
val main : {} = println_nat (delim { change 3 })

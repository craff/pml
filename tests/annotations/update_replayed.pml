// ERROR: no update, a continuation is saved before
// [k] is called twice: what follows [save] changes [t] twice, but the body of [save] is executed once.
include lib.nat
type cell = { a : nat ; b : nat }
val twice : nat → nat = fun n {
  let t : cell = { a = n, b = n };
  let r : [ First of nat → ∀x:ο, x ; Second of nat ] = save k { First[fun m { restore k Second[m] }] };
  let u : cell = update t { a = t.a + 1, b = t.b };
  case r { First[f] → f u.a | Second[m] → u.a + u.b + m } }
val main : {} = delim { println_nat (twice 3) }

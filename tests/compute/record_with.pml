// A copy of a record with other fields, of all the kinds.
include lib.nat
include lib.uint64
include lib.float64
include lib.list
type mixed = { a : nat ; b : uint64 ; c : float64 ; d : list⟨nat⟩ }
val rec turn : nat ⇒ mixed ⇒ mixed = fun n m {
  case n { 0 → m | S[p] →
    let m : mixed = { m with b = m.b + 3u64 }; let m : mixed = { m with c = m.c +ᶠ 0.5f64, a = S[m.a] };
    let d : list⟨nat⟩ = []; turn p { m with d = m.a :: d } } }
close turn
val main : {} =
  let m = turn 5 { a = 1, b = 10u64, c = 0.25f64, d = [] };
  println_nat m.a; println_nat (to_nat m.b); if m.c <ᶠ 2.8f64 { print "ok " } else { print "no " };
  case m.d { [] → print "empty\n" | x :: _ → println_nat x }

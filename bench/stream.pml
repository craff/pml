// Streams of booleans: each element is a lazy value.
include lib.nat
include lib.bool
include lib.stream

val rec pow2 : ∀a, nat ⇒ (a ⇒ a) ⇒ a ⇒ a = fun n f x {
  case n { 0 → f x | S[p] → pow2 p f (pow2 p f x) }
}
val rec alt : bool ⇒ stream⟨bool⟩ = fun b { lazy { { hd = b, tl = alt (not b) } } }
type state = { s : stream⟨bool⟩ ; acc : bool }
val step : state ⇒ state = fun st {
  let c = get st.s; { s = c.2, acc = xor st.acc c.1 }
}
close pow2 step
val main : {} =
  let st = pow2 23 step { s = map not (map not (alt true)), acc = true };
  if st.acc { print "true\n" } else { print "false\n" }

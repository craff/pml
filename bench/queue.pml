// A queue with 2^12 elements: 2^23 times, an element is added and another one is
// removed. All the elements live for the same time.
include lib.nat
include lib.bool
include lib.list

val rec pow2 : ∀a, nat ⇒ (a ⇒ a) ⇒ a ⇒ a = fun n f x {
  case n { 0 → f x | S[p] → pow2 p f (pow2 p f x) }
}
type elt = { a : bool ; b : bool }
type queue = { front : list⟨elt⟩ ; back : list⟨elt⟩ ; last : bool }
val push : queue ⇒ queue = fun q {
  let l = not q.last;
  { front = q.front, back = { a = l, b = q.last } :: q.back, last = l }
}
val pop : queue ⇒ queue = fun q {
  case q.front {
    x::f → { front = f, back = q.back, last = xor q.last x.a }
    []   → case rev q.back {
             x::f → { front = f, back = [], last = xor q.last x.b }
             []   → q
           }
  }
}
val step : queue ⇒ queue = fun q { pop (push q) }
close pow2 push pop step
val main : {} =
  let q = pow2 12 push { front = [], back = [], last = true };
  let q = pow2 23 step q;
  if q.last { print "true\n" } else { print "false\n" }

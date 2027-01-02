// Fields that may be integers or other values, changed in the block of an old record.
include lib.bool
include lib.nat
include lib.uint64

type cell⟨a⟩ = {x : a; n : nat; b : bool}
val next : ∀a, (a ⇒ a) ⇒ cell⟨a⟩ ⇒ cell⟨a⟩ = fun f r {
  let x = f r.x; update r {x = x, n = S[r.n], b = not r.b} }
val rec run : ∀a, (a ⇒ a) ⇒ nat ⇒ cell⟨a⟩ ⇒ cell⟨a⟩ =
  fun f k r { case k { Zero → r | S[k] → run f k (next f r) } }
val mk : ∀a, a ⇒ nat ⇒ cell⟨a⟩ = fun x n { {x = x, n = n, b = true} }
val step : uint64 ⇒ uint64 = fun x { x * 3u64 + 1u64 }
val two : nat ⇒ nat = fun n { S[S[n]] }
val say : bool ⇒ {} = fun b { if b { print "yes\n" } else { print "no\n" } }
val _ : {} = let r = run step 5 (mk 1u64 2);
             say (r.x =? 364u64); say r.b; println_nat r.n
val _ : {} = let r = run two 4 (mk 1 0); println_nat r.x; say r.b

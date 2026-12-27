// Several threads build and read trees of machine integers, or of other values.
include lib.bool
include lib.nat
include lib.uint64

type rec tree⟨a⟩ = [E ; N of {l : tree⟨a⟩; x : a; r : tree⟨a⟩}]

val rec build : ∀a, (a ⇒ a) ⇒ (a ⇒ a) ⇒ nat ⇒ a ⇒ tree⟨a⟩ = fun f g n x {
  case n {
    Zero → E
    S[n] →
      let l = parallel { build f g n (f x) };
      let r = build f g n (g x);
      N[{l = force l, x = x, r = r}]
  }
}
val rec mirror : ∀a, nat ⇒ tree⟨a⟩ ⇒ tree⟨a⟩ = fun k t {
  case t {
    E    → E
    N[c] → let l = parallel { mirror k c.l }; let r = mirror k c.r;
           N[{l = r, x = c.x, r = force l}]
  }
}
val rec fold : ∀a b, (a ⇒ b ⇒ b) ⇒ tree⟨a⟩ ⇒ b ⇒ b = fun f t acc {
  case t { E → acc | N[c] → fold f c.l (f c.x (fold f c.r acc)) }
}
val rec print_digits : nat ⇒ uint64 ⇒ {} = fun k n {
  case k {
    Zero → {}
    S[k] → if n =? 0u64 { {} } else {
      print_digits k (n / 2u64);
      if n % 2u64 =? 0u64 { print "0" } else { print "1" } }
  }
}
val hash : uint64 ⇒ uint64 ⇒ uint64 = fun x acc { acc * 31u64 + x }
val hash_nat : nat ⇒ uint64 ⇒ uint64 =
  fun n acc { case n { Zero → acc * 5u64 | S[_] → acc * 7u64 + 1u64 } }
val pred : nat ⇒ nat = fun n { case n { Zero → 3 | S[p] → p } }
close build mirror fold hash hash_nat print_digits
val t1 : tree⟨uint64⟩ = build (fun x { x * 2u64 }) (fun x { x * 2u64 + 1u64 }) 11 1u64
val t2 : tree⟨nat⟩ = build pred (fun x { S[x] }) 11 2
val _ : {} = print_digits 64 (fold hash (mirror 0 t1) 0u64); print "\n"
val _ : {} = print_digits 64 (fold hash_nat (mirror 0 t2) 1u64); print "\n"

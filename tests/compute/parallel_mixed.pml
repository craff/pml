// Several threads build and read trees of machine integers, or of other values, with small
// fields in the header of the blocks.
include lib.bool
include lib.nat
include lib.uint64
include lib.uint8

type rec tree⟨a⟩ = [E ; N of {l : tree⟨a⟩; x : a; r : tree⟨a⟩; h : uint8; b : bool}]

val rec build : ∀a, (a ⇒ a) ⇒ (a ⇒ a) ⇒ nat ⇒ uint8 ⇒ a ⇒ tree⟨a⟩ = fun f g n h x {
  case n {
    Zero → E
    S[n] →
      let l = parallel { build f g n (h *₈ 5u8) (f x) };
      let r = build f g n (h +₈ 77u8) (g x);
      N[{l = force l, x = x, r = r, h = h, b = h <₈ 100u8}]
  }
}
val rec mirror : ∀a, nat ⇒ tree⟨a⟩ ⇒ tree⟨a⟩ = fun k t {
  case t {
    E    → E
    N[c] → let l = parallel { mirror k c.l }; let r = mirror k c.r;
           N[{l = r, x = c.x, r = force l, h = c.h, b = c.b}]
  }
}
val rec fold : ∀a b, (uint8 ⇒ bool ⇒ a ⇒ b ⇒ b) ⇒ tree⟨a⟩ ⇒ b ⇒ b = fun f t acc {
  case t { E → acc | N[c] → fold f c.l (f c.h c.b c.x (fold f c.r acc)) }
}
val rec print_digits : nat ⇒ uint64 ⇒ {} = fun k n {
  case k {
    Zero → {}
    S[k] → if n =? 0u64 { {} } else {
      print_digits k (n / 2u64);
      if n % 2u64 =? 0u64 { print "0" } else { print "1" } }
  }
}
val small : uint8 ⇒ bool ⇒ uint64 ⇒ uint64 =
  fun h b acc { if b { acc * 3u64 + u8_to_u64 h } else { acc + u8_to_u64 h } }
val hash : uint8 ⇒ bool ⇒ uint64 ⇒ uint64 ⇒ uint64 =
  fun h b x acc { small h b acc * 31u64 + x }
val hash_nat : uint8 ⇒ bool ⇒ nat ⇒ uint64 ⇒ uint64 =
  fun h b n acc { let acc = small h b acc; case n { Zero → acc * 5u64 | S[_] → acc * 7u64 + 1u64 } }
val hash8 : uint8 ⇒ bool ⇒ uint8 ⇒ uint64 ⇒ uint64 =
  fun h b x acc { small h b acc * 11u64 + u8_to_u64 x }
val pred : nat ⇒ nat = fun n { case n { Zero → 3 | S[p] → p } }
close build mirror fold hash hash_nat hash8 print_digits
val t1 : tree⟨uint64⟩ = build (fun x { x * 2u64 }) (fun x { x * 2u64 + 1u64 }) 11 1u8 1u64
val t2 : tree⟨nat⟩ = build pred (fun x { S[x] }) 11 9u8 2
val _ : {} = print_digits 64 (fold hash (mirror 0 t1) 0u64); print "\n"
val _ : {} = print_digits 64 (fold hash_nat (mirror 0 t2) 1u64); print "\n"
val t3 : tree⟨uint8⟩ = build (fun x { x *₈ 3u8 }) (fun x { x +₈ 77u8 }) 11 5u8 200u8
val _ : {} = print_digits 64 (fold hash8 (mirror 0 t3) 1u64); print "\n"

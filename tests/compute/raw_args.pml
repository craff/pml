// Raw machine integers in the arguments and the results of the functions.
include lib.bool
include lib.nat
include lib.list
include lib.uint64
include lib.uint64_proofs

val rec print_digits : nat ⇒ uint64 ⇒ {} = fun k n {
  case k {
    Zero → {}
    S[k] → if n =? 0u64 { {} } else {
      print_digits k (n / 2u64);
      if n % 2u64 =? 0u64 { print "0" } else { print "1" } }
  }
}
val show_u64 : uint64 ⇒ {} = fun n { print "b"; print_digits 64 n; print "\n" }

val rec to_u64 : nat ⇒ uint64 = fun n { case n { Zero → 0u64 | S[p] → 1u64 + to_u64 p } }

// More raw arguments than registers, with values between them.
val rec many : nat ⇒ uint64 ⇒ uint64 ⇒ nat ⇒ uint64 ⇒ uint64 ⇒ nat ⇒ uint64 ⇒ uint64
               ⇒ nat ⇒ nat ⇒ uint64 =
  fun k a b n c d m e f p q {
    case k {
      Zero → a + 2u64 * b + 3u64 * c + 5u64 * d + 7u64 * e + 11u64 * f + to_u64 n + to_u64 q
      S[k] → many k b c m d e p f a q n
    }
  }
val _ : {} = show_u64 (many 0 1u64 2u64 3 4u64 5u64 6 7u64 8u64 9 10)
val _ : {} = show_u64 (many 5 1u64 2u64 3 4u64 5u64 6 7u64 8u64 9 10)

// Several functions for the same call, and partial applications.
val add3 : uint64 ⇒ uint64 ⇒ uint64 = fun x y { x + y + 3u64 }
val first : uint64 ⇒ uint64 ⇒ uint64 = fun x y { x }
val choose : nat ⇒ uint64 ⇒ uint64 ⇒ uint64 =
  fun n { case n { Zero → add3 | S[p] → case p { Zero → first | S[_] → fun x y { y * x } } } }
val _ : {} = show_u64 (choose 0 5u64 6u64 + choose 1 5u64 6u64 * choose 2 5u64 6u64)
val twice : (uint64 ⇒ uint64) ⇒ uint64 ⇒ uint64 = fun f x { f (f x) }
val _ : {} = show_u64 (twice (add3 10u64) 1u64 + twice (choose 2 3u64) 7u64)

// A function used with numbers and with other values.
val id : ∀a, a ⇒ a = fun x { x }
val app : ∀a b, (a ⇒ b) ⇒ a ⇒ b = fun f x { f x }
val _ : {} = show_u64 (id 5u64 + app (add3 1u64) 2u64)
val _ : {} = println_nat (id 5 +ₙ app succ 2)

// Last calls between functions with the same result, and through a polymorphic one.
val rec up : nat ⇒ uint64 ⇒ uint64 = fun k x {
  case k { Zero → x | S[k] → case k { Zero → id x | S[k] → up k (x + 1u64) } } }
val down : nat ⇒ uint64 ⇒ uint64 = fun k x { up k (x - 1u64) }
val _ : {} = show_u64 (down 101 8u64 + down 100 8u64)

// Results given by a continuation, by a lazy value, and by a branch.
val esc : uint64 ⇒ uint64 = fun x {
  let y = delim { save k { if x < 5u64 { restore k (x + 100u64) } else { x * 2u64 } } };
  y + 1u64 }
val _ : {} = show_u64 (esc 1u64 + esc 6u64)
val lz : uint64 ⇒ lazy⟨uint64⟩ = fun x { lazy { print "."; x * x } }
val _ : {} = let l = lz 7u64; show_u64 (force l + force l)
val clamp : uint64 ⇒ nat ⇒ uint64 = fun x n {
  let y = if x < 10u64 { x } else { case n { Zero → 10u64 | S[_] → x - 1u64 } };
  y * y + x }
val _ : {} = show_u64 (clamp 3u64 0 + clamp 30u64 0 + clamp 30u64 1)

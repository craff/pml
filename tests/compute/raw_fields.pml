// Fields with raw machine integers, and values at the same time.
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
// In base 2.
val show_u64 : uint64 ⇒ {} = fun n { print "b"; print_digits 64 n; print "\n" }

// Records of different shapes read by the same projections.
type abc = {a : uint64; b : nat; c : uint64}
type bcd = {b : nat; c : uint64; d : nat; e : nat}
val get_bc : {b : nat; c : uint64; ⋯} ⇒ uint64 = fun r {
  case r.b { Zero → r.c | S[_] → r.c + 1u64 } }
val r1 : nat ⇒ uint64 ⇒ abc = fun n x { {a = x * 2u64, b = n, c = x} }
val r2 : nat ⇒ uint64 ⇒ bcd = fun n x { {b = n, c = x, d = S[n], e = 0} }
val _ : {} = let r = r1 1 20u64; show_u64 (get_bc r + r.a)
val _ : {} = let r = r2 0 9u64; show_u64 (get_bc r); println_nat (r.d +ₙ r.e)

// The polymorphic functions get blocks when they are used with other types.
val rec fold : ∀a b, (a ⇒ b ⇒ a) ⇒ a ⇒ list⟨b⟩ ⇒ a =
  fun f a l { case l { [] → a | x::l → fold f (f a x) l } }
val _ : {} = show_u64 (fold (+) 0u64 (3u64 :: 4u64 :: 5u64 :: []))
val _ : {} = println_nat (fold (fun a b { a +ₙ b }) 0 (3 :: 4 :: 5 :: []))

// Constructors with and without argument, and a list of numbers only.
type num = [Zz ; Num of uint64 ; Both of {n : uint64; l : nat}]
val value : num ⇒ uint64 = fun x {
  case x { Zz → 0u64 | Num[n] → n | Both[p] → case p.l { Zero → p.n | S[_] → p.n + p.n } } }
val rec nums : list⟨num⟩ ⇒ uint64 = fun l {
  case l { [] → 0u64 | x::l → value x + 10u64 * nums l } }
val _ : {} = show_u64 (nums (Num[7u64] :: Zz :: Both[{n = 3u64, l = 2}] :: Both[{n = 1u64, l = 0}] :: []))

// Closures and lazy values with numbers and other values.
val clos : uint64 ⇒ nat ⇒ uint64 ⇒ uint64 = fun x n {
  let y = x * x; let z = y + 1u64;
  fun t { case n { Zero → y + t | S[_] → z * t + y } } }
val _ : {} = let f = clos 5u64 3; let g = clos 6u64 0; show_u64 (f 2u64 + g 1u64)
val lz : uint64 ⇒ nat ⇒ lazy⟨uint64⟩ = fun x n {
  let y = x + 1u64;
  lazy { print "."; case n { Zero → x | S[_] → y * x } } }
val _ : {} = let l = lz 6u64 1; show_u64 (force l + force l)

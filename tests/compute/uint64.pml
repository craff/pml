// Machine integers in the compiled code.
include lib.bool
include lib.nat
include lib.list
include lib.uint64
include lib.uint64_proofs

val digit : uint64 ⇒ {} = fun n {
  if n =? 0u64 { print "0" } else { if n =? 1u64 { print "1" }
  else { if n =? 2u64 { print "2" } else { if n =? 3u64 { print "3" }
  else { if n =? 4u64 { print "4" } else { if n =? 5u64 { print "5" }
  else { if n =? 6u64 { print "6" } else { if n =? 7u64 { print "7" }
  else { if n =? 8u64 { print "8" } else { print "9" } } } } } } } } }
}

// A number smaller than 2^64 has at most 20 digits.
val rec print_digits : nat ⇒ uint64 ⇒ {} = fun k n {
  case k {
    Zero → {}
    S[k] → if n < 10u64 { digit n }
           else { print_digits k (n / 10u64); digit (n % 10u64) }
  }
}
val show_u64 : uint64 ⇒ {} = fun n { print_digits 20 n; print "\n" }

val max : uint64 = 0u64 - 1u64
val _ : {} = show_u64 max
val _ : {} = show_u64 (max * max)
val _ : {} = show_u64 (max / 7u64 + max % 7u64)
val _ : {} = if max < 1u64 { print "bad\n" } else { print "unsigned\n" }

// The numbers in a polymorphic list, in a record, in a closure and in a lazy value.
val rec sum : list⟨uint64⟩ ⇒ uint64 = fun l { case l { [] → 0u64 | x::l → x + sum l } }
val rec range : nat ⇒ uint64 ⇒ list⟨uint64⟩ =
  fun k n { case k { Zero → [] | S[k] → n :: range k (n + 1u64) } }
val _ : {} = show_u64 (sum (range 20 5u64))
val add_all : uint64 ⇒ list⟨uint64⟩ ⇒ list⟨uint64⟩ = fun n l {
  let m = n * n; map (fun x { x + m }) l
}
val _ : {} = show_u64 (sum (add_all 9u64 (range 20 5u64)))
val pair : uint64 ⇒ {a : uint64; b : uint64} =
  fun n { let m = n + 1u64; {a = m, b = m * m} }
val _ : {} = let p = pair 41u64; show_u64 (p.a + p.b)
val _ : {} = let x = max / 2u64; let l = lazy { print "once "; x + 1u64 };
             show_u64 (force l + force l)

// A loop whose number of turns is given by an unary integer.
val rec fibo : nat ⇒ uint64 ⇒ uint64 ⇒ uint64 =
  fun k a b { case k { Zero → a | S[k] → fibo k b (a + b) } }
val _ : {} = show_u64 (fibo 93 0u64 1u64)
val _ : {} = show_u64 (fibo (to_nat 50u64) 0u64 1u64)
val _ : {} = println_nat (to_nat (7u64 * 6u64))

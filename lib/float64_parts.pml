// The sign, the mantissa and the exponent of a number of [float64], as machine integers.
include lib.bool
include lib.nat
include lib.float64
include lib.uint64
include lib.uint64_order
include lib.uint64_rec

// The value of a finite number is mantissa * 2^exponent * 2^-1074, with its sign.
// Other names, for the files where the symbols of the mathematical integers hide these ones.
val u64_leq : uint64 ⇒ uint64 ⇒ bool = leq
val u64_lt : uint64 ⇒ uint64 ⇒ bool = lt
val eq_zero64 : ∀n∈uint64, n =? 0u64 ⇒ n ≡ 0u64 = fun n h { use eq_nat n 0u64; use to_nat_zero;
  case to_nat n { Zero → to_nat_inj n 0u64 {} | S[_] → ✂ } }
val u64_add_nat : ∀x y∈uint64, x ≤ x + y ⇒ to_nat (x + y) ≡ to_nat x +ₙ to_nat y = add_nat

type parts64 = { negative : bool ; mantissa : uint64 ; exponent : uint64 }

// The exponent is 2046 for the infinities and "not a number".
val f64_parts : float64 ⇒ parts64 = fun x {
  let bits = f64_to_bits x;
  let e = u64_and (u64_shr bits 52u64) 2047u64;
  let m = u64_and bits 4503599627370495u64;
  let negative : bool = 9223372036854775808u64 ≤ bits;
  if e =? 0u64 { { negative = negative, mantissa = m, exponent = 0u64 } }
  else { { negative = negative, mantissa = m + 4503599627370496u64, exponent = e - 1u64 } }
}
val f64_finite : float64 ⇒ bool = fun x { (f64_parts x).exponent ≤ 2045u64 }

// The bits of m * 2^e, for m < 2^53 and e ≤ 2045. The mantissa is doubled as long as it is too small.
val rec f64_encode : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ uint64 = fun e m {
  case e {
    0u64     → m
    p + 1u64 → if m < 4503599627370496u64 { f64_encode p (2u64 * m) } else { m + u64_shl (e.int) 52u64 }
  }
}
// The number with this sign, this mantissa and this exponent.
val f64_make : bool ⇒ uint64 ⇒ uint64 ⇒ float64 = fun negative m e {
  let b = f64_encode (sized e) m;
  if negative { f64_of_bits (b + 9223372036854775808u64) } else { f64_of_bits b }
}

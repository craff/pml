// The sign, the mantissa and the exponent of a number of [float32], as machine integers.
include lib.bool
include lib.nat
include lib.uint32
include lib.float32
include lib.uint64
include lib.uint64_order
include lib.uint64_rec

// The value of a finite number is mantissa * 2^exponent * 2^-149, with its sign.
// Other names, for the files where the symbols of the mathematical integers hide these ones.
val u64_leq : uint64 ⇒ uint64 ⇒ bool = leq
val u64_lt : uint64 ⇒ uint64 ⇒ bool = lt
val eq_zero64 : ∀n∈uint64, n =? 0u64 ⇒ n ≡ 0u64 = fun n h { use eq_nat n 0u64; use to_nat_zero;
  case to_nat n { Zero → to_nat_inj n 0u64 {} | S[_] → ✂ } }
val u64_add_nat : ∀x y∈uint64, x ≤ x + y ⇒ to_nat (x + y) ≡ to_nat x +ₙ to_nat y = add_nat

type parts32 = { negative : bool ; mantissa : uint64 ; exponent : uint64 }

// The exponent is 254 for the infinities and "not a number".
val f32_parts : float32 ⇒ parts32 = fun x {
  let bits = u32_to_u64 (f32_to_bits x);
  let e = u64_and (u64_shr bits 23u64) 255u64;
  let m = u64_and bits 8388607u64;
  let negative : bool = 2147483648u64 ≤ bits;
  if e =? 0u64 { { negative = negative, mantissa = m, exponent = 0u64 } }
  else { { negative = negative, mantissa = m + 8388608u64, exponent = e - 1u64 } }
}
val f32_finite : float32 ⇒ bool = fun x { (f32_parts x).exponent ≤ 253u64 }

// The bits of m * 2^e, for m < 2^24 and e ≤ 253. The mantissa is doubled as long as it is too small.
val rec f32_encode : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ uint64 = fun e m {
  case e {
    0u64     → m
    p + 1u64 → if m < 8388608u64 { f32_encode p (2u64 * m) } else { m + u64_shl (e.int) 23u64 }
  }
}
// The number with this sign, this mantissa and this exponent.
val f32_make : bool ⇒ uint64 ⇒ uint64 ⇒ float32 = fun negative m e {
  let b = f32_encode (sized e) m;
  if negative { f32_of_bits (u32_of_u64 (b + 2147483648u64)) } else { f32_of_bits (u32_of_u64 b) }
}

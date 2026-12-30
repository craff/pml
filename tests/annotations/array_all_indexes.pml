// ERROR: Failed to prove an equational relation
// This array has 2^64 elements: it is not empty.
include lib.nat
include lib.bool
include lib.array
val e1 : inside (array_make 0u64 18446744073709551615u64 {}) 5u64 ≡ false = qed
val bad : ∀x:ο, x =
  use inside_make 0u64 18446744073709551615u64 {} 5u64; use e1; ✂
val zero_one : 0u64 ≡ 1u64 = bad
val boom : nat = bad

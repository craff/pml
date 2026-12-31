// ERROR: The type of the indexes of this array is too small
include lib.nat
include lib.bool
include lib.uint64
include lib.uint8
include lib.int8
include lib.array
include lib.index
val t : array⟨uint64,bool⟩ = [| 18446744073709551615u64 : true, false |]
val e1 : inside t 18446744073709551615u64 ≡ true = qed
val e2 : array_max t ≡ 0u64 = qed
val bad : ∀x:ο, x = use inside_law t 18446744073709551615u64; use e1; ✂

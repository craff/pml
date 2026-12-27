// Machine integers: computations in the proofs, constants and laws.
include lib.bool
include lib.nat
include lib.uint64
include lib.uint64_proofs

val t1 : 5u64 + 7u64 ≡ 12u64 = qed
val t2 : 18446744073709551615u64 + 2u64 ≡ 1u64 = qed
val t3 : 2u64 - 3u64 ≡ 18446744073709551615u64 = qed
val t4 : 100u64 / 7u64 ≡ 14u64 = qed
val t5 : 100u64 % 7u64 ≡ 2u64 = qed
val t6 : 9223372036854775808u64 < 9223372036854775809u64 = qed
val t7 : (3u64 == 4u64) ≡ false = qed

val ¬ bad1 : 3u64 + 1u64 ≡ 5u64 = qed
val ¬ bad2 : 1u64 / 0u64 ≡ 0u64 = qed
val ¬ bad3 : ∀x y∈uint64, x ≤ x + y = fun x y { qed }
val ¬ bad8 : uint64 = 1u64 / 0u64
val ¬ bad9 : uint64 ⇒ uint64 ⇒ uint64 = primitive uint64_div
val ¬ bad4 : uint64 = 5
val ¬ bad5 : nat = 5u64

// The equations are admitted by [axiom], not the rest of the type.
val ¬ bad6 : uint64 = axiom
val ¬ bad7 : bool | 0u64 ≡ 1u64 = axiom

val f : uint64 ⇒ uint64 = fun x { if x < 10u64 { x + 1u64 } else { 0u64 } }
val t8 : f 3u64 ≡ 4u64 = qed
val t9 : ∀x∈uint64, x < 10u64 ⇒ f x ≡ x + 1u64 = fun x h { qed }

val t10 : ∀x y∈uint64, (x + y) - x ≡ y =
  fun x y { use add_comm x y; use add_sub y x; qed }

// No overflow with small numbers.
val t11 : to_nat 2u64 ≡ S[S[Zero]] = use to_nat_two; qed

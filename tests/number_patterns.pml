// Machine integers inside patterns: the tests are done in the order of the lines.
include lib.nat
include lib.bool
include lib.list
include lib.option
include lib.int32
include lib.uint8
include lib.uint64
include lib.uint64_order

val name : uint64 ⇒ nat = fun n { case n { 0u64 → 10 | 5u64 → 15 | 7u64 → 17 | _ → 0 } }
val _ : name 5u64 ≡ 15 = qed
val _ : name 6u64 ≡ 0 = qed

val first : list⟨uint64⟩ ⇒ nat = fun l { case l { 0u64 :: _ → 1 | _ :: 0u64 :: _ → 2 | x :: _ → name x | [] → 0 } }
val _ : first (3u64 :: 0u64 :: []) ≡ 2 = qed
val both : uint8 ⇒ option⟨int32⟩ ⇒ nat = fun a b {
  case (a, b) { (65u8, Some[-1i32]) → 1 | (65u8, _) → 2 | (_, None) → 3 | (_, Some[x]) → 4 } }
val _ : both 65u8 Some[-1i32] ≡ 1 = qed
val _ : both 66u8 None ≡ 3 = qed

// In a proof, a line gives [n =? 0u64], and the last one [¬ n =? 0u64].
val positive : uint64 ⇒ bool = fun n { case n { 0u64 → false | _ → true } }
val positive_law : ∀n∈uint64, positive n ⇒ ¬ n =? 0u64 = fun n h { case n { 0u64 → qed | _ → qed } }
val zero_law : ∀n∈uint64, ¬ positive n ⇒ n ≡ 0u64 = fun n h { case n { 0u64 → use eq_equal n 0u64 {}; qed | _ → qed } }

// Variables of a shader that are a list: their number is only known when the program runs.
include lib.bool
include lib.nat
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.float32
include lib.shader

type row⟨n:τ,v:ο⟩ = ∃l:ι, l∈(list⟨v⟩ | length l ≡ n)

// The numbers from i + 1 to i + n are not zero: they do not go over the largest one.
val rec room : uint64 ⇒ nat ⇒ bool = fun i n { case n { Zero → true | S[n] → not (i + 1u64 =? 0u64) && room (i + 1u64) n } }
val rec read_from : ∀v, (uint64 ⇒ v) ⇒ uint64 ⇒ ∀n∈nat, row⟨n,v⟩ = fun f i n { case n { Zero → [] | S[n] → f i :: read_from f (i + 1u64) n } }

val rec room_before : ∀i∈uint64, ∀n∈nat, ¬ i + 1u64 =? 0u64 ⇒ room (i + 1u64) n ⇒ room i n = fun i n h r {
  case n { Zero → qed | S[m] → if i + 1u64 + 1u64 =? 0u64 { qed } else { use room_before (i + 1u64) m {} {}; qed } } }
val rec read_shift : ∀v, ∀d x∈v, ∀l∈list⟨v⟩, ∀i∈uint64, ∀n∈nat, room i n ⇒
    read_from (number_at d (x :: l)) (i + 1u64) n ≡ read_from (number_at d l) i n = fun d x l i n h {
  case n { Zero → qed | S[m] →
    if i + 1u64 =? 0u64 { qed } else { use read_shift d x l (i + 1u64) m {}; use add_sub i 1u64; qed } } }
val rec read_all : ∀v, ∀d∈v, ∀l∈list⟨v⟩, room 0u64 (length l) ⇒ read_from (number_at d l) 0u64 (length l) ≡ l = fun d l h {
  case l { [] → qed | x :: m →
    if 0u64 + 1u64 =? 0u64 { qed } else {
      let n = length m; use room_before 0u64 n {} {}; use read_shift d x m 0u64 n {}; use read_all d m {}; qed } } }

val row_layout : ∀n∈nat, room 0u64 n ⇒ uint64 ⇒ layout⟨row⟨n⟩⟩ = fun n h size {
  { size = size, write = fun u { u }, read = fun f { read_from f 0u64 n }, law = fun u d { use read_all d u {}; qed } } }

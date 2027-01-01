// Arrays with the indexes from 0 to [n]: there is no test for the indexes which are proved
// to be at most [n].
include lib.bool
include lib.nat
include lib.nat_proofs
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.array

type vector⟨a,n⟩ = ∃t, t∈((array⟨uint64,a⟩ | array_min t ≡ 0u64) | array_max t ≡ n)
type upto⟨n⟩ = ∃i, i∈(uint64 | i ≤ n)


val vector_get : ∀a, ∀n∈uint64, vector⟨a,n⟩ ⇒ upto⟨n⟩ ⇒ a = fun n t i {
  use inside_law t i; use zero_leq64 i; array_get t i }
val vector_init : ∀a, ∀n∈uint64, (upto⟨n⟩ ⇒ a) ⇒ vector⟨a,n⟩ = fun n f {
  use zero_leq64 n; use min_init 0u64 n f {}; use max_init 0u64 n f {}; array_init 0u64 n f }

val pred_leq : ∀x n∈uint64, ¬ x =? 0u64 ⇒ x ≤ n ⇒ x - 1u64 ≤ n = fun x n h1 h2 {
  let y = x - 1u64;
  use to_nat_zero; use eq_nat x 0u64; use dec64 x {}; use leq_nat 0u64 x; use lt_nat 0u64 x;
  use pos_leq_one x {}; use sub_lt x 1u64 {} {}; use lt_leq y x {}; leq_trans64 y x n {} {} }

// The composition of [f k], ..., [f 1] and [f 0], in this order.
val rec #loop down : ∀a, ∀n∈uint64, (upto⟨n⟩ ⇒ a ⇒ a) ⇒ ∀o, ∀k∈sized64⟨o⟩, k.int ≤ n ⇒ a ⇒ a =
  fun n f k h acc {
    let i = k.int; let acc = f i acc;
    case k {
      0u64     → acc
      p + 1u64 → use pred_leq i n {} {}; down n f p {} acc
    }
  }

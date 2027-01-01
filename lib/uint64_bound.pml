// There is no overflow when the result in [nat] is not larger than a machine integer.
include lib.bool
include lib.nat
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order

val add_bound : ∀x y u∈uint64, to_nat x +ₙ to_nat y ≤ₙ to_nat u ⇒ to_nat (x + y) ≡ to_nat x +ₙ to_nat y = fun x y u h {
  let m = to_nat x; let n = to_nat y; let s = m +ₙ n; let r = machine_nat u s {}; let z : uint64 = r;
  show to_nat z ≡ s; use nat_add_comm m n; use leq_add_l n m; use leq_nat x z; use sub_nat z x {}; use add_minus_same n m;
  let d = z - x; use to_nat_inj d y {}; use sub_add z x; use add_comm x y; qed }

val mul_zero : ∀x∈uint64, x * 0u64 ≡ 0u64 = fun x {
  let p = x * 0u64; use add_zero 0u64; use mul_dist x 0u64 0u64; use add_sub p p; use sub_self p; qed }
val mul_next : ∀x y∈uint64, (x + 1u64) * y ≡ x * y + y = fun x y {
  let s = x + 1u64; use mul_comm s y; use mul_dist y x 1u64; use mul_one y; use mul_comm x y; qed }

val rec mul_bound_from : ∀m∈nat, ∀x y u∈uint64, to_nat x ≡ m ⇒ m *ₙ to_nat y ≤ₙ to_nat u ⇒ to_nat (x * y) ≡ m *ₙ to_nat y =
  fun m x y u e h {
    let n = to_nat y; use to_nat_zero;
    case m {
      Zero → use to_nat_inj x 0u64 {}; use mul_comm 0u64 y; use mul_zero y; qed
      S[l] →
        if x =? 0u64 { use eq_equal x 0u64 {}; ✂ } else {
          use dec64 x {}; let w = x - 1u64; show to_nat w ≡ l; use sub_add x 1u64; use mul_next w y; use succ_mul l n;
          let p = l *ₙ n; use nat_add_comm n p; use leq_add_l n p; use nat_leq_trans p (n +ₙ p) (to_nat u) {} {};
          use mul_bound_from l w y u {} {}; let q = w * y; use add_bound q y u {}; qed } } }
val mul_bound : ∀x y u∈uint64, to_nat x *ₙ to_nat y ≤ₙ to_nat u ⇒ to_nat (x * y) ≡ to_nat x *ₙ to_nat y =
  fun x y u h { mul_bound_from (to_nat x) x y u {} {} }

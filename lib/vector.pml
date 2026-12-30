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

val zero_leq64 : ∀x∈uint64, 0u64 ≤ x =
  fun x { use to_nat_zero; use leq_nat 0u64 x; use zero_leq (to_nat x); qed }

val vector_get : ∀a, ∀n∈uint64, vector⟨a,n⟩ ⇒ upto⟨n⟩ ⇒ a = fun n t i {
  use inside_law t i; use zero_leq64 i; array_get t i }
val vector_init : ∀a, ∀n∈uint64, (upto⟨n⟩ ⇒ a) ⇒ vector⟨a,n⟩ = fun n f {
  use zero_leq64 n; use min_init 0u64 n f {}; use max_init 0u64 n f {}; array_init 0u64 n f }

val pred_leq : ∀x n∈uint64, (x =? 0u64) ≡ false ⇒ x ≤ n ⇒ x - 1u64 ≤ n = fun x n h1 h2 {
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

// The same as [vector_init], with a task for the computation of [size] elements.
type part_function⟨a,lo,hi⟩ = between⟨lo,hi⟩ ⇒ a
val block_function : ∀a, ∀n∈uint64, (upto⟨n⟩ ⇒ a) ⇒ ∀lo hi∈uint64, hi ≤ n ⇒ part_function⟨a,lo,hi⟩ =
  fun n f lo hi h i { use leq_trans64 i hi n {} {}; f i }
val block_init : ∀a, ∀n∈uint64, (upto⟨n⟩ ⇒ a) ⇒ ∀lo hi∈uint64, hi ≤ n ⇒ array⟨uint64,a⟩ =
  fun n f lo hi h { array_init lo hi (block_function n f lo hi h) }
// The task number [c], and the element [i] read in the result of its task.
val par_block : ∀a, ∀n∈uint64, pos64 ⇒ (upto⟨n⟩ ⇒ a) ⇒ uint64 ⇒ parallel⟨array⟨uint64,a⟩⟩ = fun n size f c {
  let lo = c * size; let hi = lo + (size - 1u64);
  if hi ≤ n { parallel { block_init n f lo hi {} } }
  else { use leq_refl64 n; parallel { block_init n f lo n {} } }
}
val par_element : ∀a, ∀n m∈uint64, pos64 ⇒ (upto⟨n⟩ ⇒ a) ⇒ vector⟨parallel⟨array⟨uint64,a⟩⟩,m⟩ ⇒ upto⟨n⟩ ⇒ a =
  fun n m size f tasks i {
    let c = i / size;
    // the tests are always true
    if c ≤ m {
      let t = force (vector_get m tasks c);
      if inside t i { array_get t i } else { f i }
    } else { f i }
  }
val par_init : ∀a, ∀n∈uint64, pos64 ⇒ (upto⟨n⟩ ⇒ a) ⇒ vector⟨a,n⟩ = fun n size f {
  let m = n / size; let tasks = vector_init m (par_block n size f);
  vector_init n (par_element n m size f tasks) }

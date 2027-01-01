// ERROR: no update
// The two parts have common elements: the task may read what the program changes.
include lib.bool
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.array
include lib.index
include lib.array_part
include lib.string_print
include lib.chars
type piece⟨lo:τ,hi:τ⟩ = between_part⟨uint64,uint64,lo,hi⟩
val rec sum_from : ∀o, sized64⟨o⟩ ⇒ ∀lo hi∈uint64, piece⟨lo,hi⟩ ⇒ uint64 ⇒ uint64 = fun k lo hi t i {
  case k { 0u64 → 0u64 | k + 1u64 → if lo ≤ i && i ≤ hi { use inside_bounds index_u64 lo hi t i {} {}; array_get t i + sum_from k lo hi t (i + 1u64) } else { 0u64 } } }
val sum : ∀lo hi∈uint64, piece⟨lo,hi⟩ ⇒ uint64 = fun lo hi t { sum_from (sized 1000u64) lo hi t lo }
val rec zero_from : ∀o, sized64⟨o⟩ ⇒ ∀lo hi∈uint64, piece⟨lo,hi⟩ ⇒ uint64 ⇒ piece⟨lo,hi⟩ = fun k lo hi t i {
  case k { 0u64 → t | k + 1u64 → if lo ≤ i && i ≤ hi { use inside_bounds index_u64 lo hi t i {} {}; zero_from k lo hi (part_update t i 0u64) (i + 1u64) } else { t } } }
val zero : ∀lo hi∈uint64, piece⟨lo,hi⟩ ⇒ piece⟨lo,hi⟩ = fun lo hi t { zero_from (sized 1000u64) lo hi t lo }
val say : uint64 ⇒ {} = fun n { print_str (concat (decimal n :: "\n" :: [])) }
val go : ∀m1 m2∈uint64, piece⟨0u64,31u64⟩ ⇒ {} = fun m1 m2 t {
  let ix = index_u64; let lo = 0u64; let hi = 31u64; let c1 = m1 - 1u64; let c2 = m2 - 1u64;
  if (lo ≤ c1 && m1 ≤ hi) && (not (m1 ≤ c1) && (m1 - lo) % 8u64 =? 0u64) {
  if (lo ≤ c2 && m2 ≤ hi) && (not (m2 ≤ c2) && (m2 - lo) % 8u64 =? 0u64) {
    use sub_add m1 1u64; use sub_add m2 1u64;
    let l = part_left ix lo c1 m1 hi t {} Any[{}]; let r = part_right ix lo c2 m2 hi t {} Any[{}]; let a = parallel { sum lo c1 l }; let r = zero m2 hi r; say (force a + sum m2 hi r)
  } else { {} } } else { {} } }
val main : {} = let t = array_init 0u64 31u64 (fun i { 5u64 }); use min_init 0u64 31u64 (fun i { 5u64 }) {}; use max_init 0u64 31u64 (fun i { 5u64 }) {}; go 16u64 8u64 t

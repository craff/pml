// ERROR: no update
// The array is in a constructor, and the index is not the same in the next call: its left part has elements of the right part of the first call.
include lib.bool
include lib.nat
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
val rec clear_from : ∀o, sized64⟨o⟩ ⇒ ∀lo hi∈uint64, piece⟨lo,hi⟩ ⇒ uint64 ⇒ piece⟨lo,hi⟩ = fun k lo hi t i {
  case k { 0u64 → t | k + 1u64 → if lo ≤ i && i ≤ hi { use inside_bounds index_u64 lo hi t i {} {}; clear_from k lo hi (part_update t i 0u64) (i + 1u64) } else { t } } }
val clear : ∀lo hi∈uint64, piece⟨lo,hi⟩ ⇒ piece⟨lo,hi⟩ = fun lo hi t { clear_from (sized 1000u64) lo hi t lo }
val say : uint64 ⇒ {} = fun n { print_str (concat (decimal n :: "\n" :: [])) }
type box = [ Box of piece⟨0u64,31u64⟩ ]
val rec go : nat ⇒ uint64 ⇒ box ⇒ uint64 = fun k m b { case b { Box[t] →
  let ix = index_u64; let lo = 0u64; let hi = 31u64; let c = m - 1u64;
  if (lo ≤ c && m ≤ hi) && (not (m ≤ c) && (m - lo) % 8u64 =? 0u64) {
    use sub_add m 1u64;
    case k {
      0    → let l = part_left ix lo c m hi t {} Any[{}]; let l = clear lo c l; sum lo c l
      S[k] → let r = part_right ix lo c m hi t {} Any[{}]; let a = sum m hi r; let b = go k (m + 8u64) Box[t]; a + sum m hi r + b }
  } else { 0u64 } } }
val main : {} = let t = array_init 0u64 31u64 (fun i { 5u64 }); use min_init 0u64 31u64 (fun i { 5u64 }) {}; use max_init 0u64 31u64 (fun i { 5u64 }) {}; say (go 1 8u64 Box[t])

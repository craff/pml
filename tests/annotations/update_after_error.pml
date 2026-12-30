// ERROR: no update
include lib.bool
include lib.nat
include lib.uint64
include lib.array
type arr = array⟨uint64,uint64⟩
// The array is updated, then an error is raised, and the old array is read after [save].
val bad : arr ⇒ uint64 → uint64 = fun t a {
  if inside t 0u64 {
    let c = save k { let u = array_update t 0u64 a;
                     if a < 5u64 { restore k 1u64 } else { if inside u 0u64 { array_get u 0u64 } else { 2u64 } } };
    c + array_get t 0u64 } else { 0u64 } }
val main : {} = let r = delim { bad (array_make 0u64 9u64 0u64) 3u64 }; print_nat (to_nat r)

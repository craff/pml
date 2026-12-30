// ERROR: no update
include lib.bool
include lib.nat
include lib.uint64
include lib.array
include lib.error
type arr = array⟨uint64,uint64⟩
// The old array is read after the error, which comes after the update.
val bad : arr ⇒ uint64 → uint64 = fun t a {
  catch (fun fail { if inside t 0u64 { let u = array_update t 0u64 a; if a < 5u64 { 1u64 } else { if inside u 0u64 { fail {} } else { 2u64 } } } else { 0u64 } })
        (fun _ { if inside t 0u64 { array_get t 0u64 } else { 3u64 } }) }
val main : {} = let r = delim { bad (array_make 0u64 9u64 0u64) 7u64 }; print_nat (to_nat r)

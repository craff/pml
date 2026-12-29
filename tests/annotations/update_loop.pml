// ERROR: no update, variable of a loop
include lib.uint64
include lib.array
type table = array⟨uint64,uint64⟩
val get : table ⇒ uint64 = fun t { if inside t 0u64 { array_get t 0u64 } else { 0u64 } }
val f : table ⇒ table = fun t {
  array_init 0u64 3u64 (fun i { if inside t 0u64 { get (array_update t 0u64 (get t + i)) } else { i } }) }
val main : {} = if get (f (array_init 0u64 9u64 (fun i { i }))) =? 0u64 { print "a\n" } else { print "b\n" }

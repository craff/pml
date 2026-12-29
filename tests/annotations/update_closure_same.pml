// ERROR: no update
include lib.bool
include lib.uint64
include lib.array
type table = array⟨uint64,uint64⟩
val get : table ⇒ uint64 ⇒ uint64 = fun t i { if inside t i { array_get t i } else { 0u64 } }
val put : table ⇒ uint64 ⇒ uint64 ⇒ table = fun t i x { if inside t i { array_update t i x } else { t } }
val make : uint64 ⇒ table = fun n { array_init 0u64 9u64 (fun i { i + n }) }
val say : uint64 ⇒ {} = fun x { if x =? 0u64 { print "0\n" } else { print "+\n" } }
val change : (uint64 ⇒ uint64) ⇒ table ⇒ table = fun f t { let t = put t 1u64 (f 0u64); put t 2u64 (f 1u64) }
val main : {} = let t = make 3u64; let u = change (fun i { get t i }) t; say (get u 2u64)

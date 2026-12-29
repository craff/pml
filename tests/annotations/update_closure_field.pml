// ERROR: no update
include lib.bool
include lib.uint64
include lib.array
type table = array⟨uint64,uint64⟩
val get : table ⇒ uint64 ⇒ uint64 = fun t i { if inside t i { array_get t i } else { 0u64 } }
val put : table ⇒ uint64 ⇒ uint64 ⇒ table = fun t i x { if inside t i { array_update t i x } else { t } }
val make : uint64 ⇒ table = fun n { array_init 0u64 9u64 (fun i { i + n }) }
val say : uint64 ⇒ {} = fun x { if x =? 0u64 { print "0\n" } else { print "+\n" } }
type box = { f : uint64 ⇒ uint64 }
val store : (uint64 ⇒ uint64) ⇒ box = fun f { let x = f 0u64; { f = f } }
val main : {} = let t = make 3u64; let b = store (fun i { get t i }); let u = put t 0u64 0u64; say (get u 0u64 + b.f 0u64)

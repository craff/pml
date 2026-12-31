// ERROR: C does not change this array
include lib.nat
include lib.uint64
include lib.array
include lib.uint8
include lib.int32
type bytes = array⟨uint64,uint8⟩
extern "string.h" val f : ∀t∈bytes, bytes ⇒ uint64 ⇒ꜝ { t : bytes ; result : int32 } = memcmp
val main : {} = let t = array_make 0u64 3u64 1u8; let u = array_make 0u64 3u64 1u8; let r = f t u 2u64; {}

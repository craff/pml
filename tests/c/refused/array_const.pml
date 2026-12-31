// ERROR: C may change it
include lib.nat
include lib.uint64
include lib.array
include lib.uint8
include lib.int32
type bytes = array⟨uint64,uint8⟩
extern "string.h" val f : bytes ⇒ bytes ⇒ uint64 ⇒ꜝ {} = memmove
val main : {} = let t = array_make 0u64 3u64 1u8; f t t 2u64

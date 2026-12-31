// ERROR: not the same number of bits
include lib.nat
include lib.uint64
include lib.array
include lib.uint8
include lib.int32
type bytes = array⟨uint64,uint8⟩
extern "stdlib.h" val f : array⟨uint64,int32⟩ ⇒ꜝ int32 = atoi
val main : {} = let r = f (array_make 0u64 3u64 1i32); {}

// ERROR: not the same number of bits
include lib.int32
include lib.int64
include lib.uint32
include lib.float32
extern "stdlib.h" val f : int64 ⇒ꜝ int64 = abs
val main : {} = let r = f 1i64; {}

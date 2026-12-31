// ERROR: not the same number of bits
include lib.int32
include lib.int64
include lib.uint32
include lib.float32
extern "limits.h" val f : {} ⇒ꜝ int64 = "INT_MAX"
val main : {} = let r = f {}; {}

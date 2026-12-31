// ERROR: this function of C has a result
include lib.int32
include lib.int64
include lib.uint32
include lib.float32
extern "stdlib.h" val f : int32 ⇒ꜝ {} = abs
val main : {} = let r = f 1i32; {}

// ERROR: a floating point number and an integer
include lib.int32
include lib.int64
include lib.uint32
include lib.float32
extern "stdlib.h" val f : float32 ⇒ꜝ int32 = abs
val main : {} = let r = f 1.0f32; {}

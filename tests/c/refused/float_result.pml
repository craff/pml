// ERROR: This result may change with the library of C
include lib.int32
include lib.int64
include lib.uint32
include lib.float32
extern "math.h" val f : float32 ⇒ float32 = sinf
val main : {} = let r = f 1.0f32; {}

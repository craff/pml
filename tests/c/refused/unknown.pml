// ERROR: no_function
include lib.int32
include lib.int64
include lib.uint32
include lib.float32
extern "stdlib.h" val f : int32 ⇒ꜝ int32 = no_function
val main : {} = let r = f 1i32; {}

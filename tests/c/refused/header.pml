// ERROR: no_header.h
include lib.int32
include lib.int64
include lib.uint32
include lib.float32
extern "no_header.h" val f : int32 ⇒ꜝ int32 = abs
val main : {} = let r = f 1i32; {}

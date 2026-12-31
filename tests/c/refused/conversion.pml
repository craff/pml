// ERROR: implicit conversion
include lib.nat
include lib.uint64
include lib.int32
extern "stdio.h" val f : ∀c∈uint64, {} ⇒ꜝ int32 = "putchar(c)"
val main : {} = let r = f 1u64 {}; {}

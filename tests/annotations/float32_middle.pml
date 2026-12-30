// ERROR: No parse
// This constant is between 0 and the smallest float32: it would be rounded twice.
include lib.float32
val x : float32 = 0x1.00000000000001p-150f32

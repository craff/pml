// ERROR: a new array in the result of
include lib.nat
include lib.uint64
include lib.array
include lib.uint8
include lib.int32
type bytes = array⟨uint64,uint8⟩
extern "string.h" val f : ∀t∈bytes, uint64 ⇒ꜝ { u : bytes } = bzero
val main : {} = {}

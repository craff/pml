// ERROR: no update
include lib.nat
include lib.uint64
include lib.array
include lib.uint8
include lib.int32
type bytes = array⟨uint64,uint8⟩
extern "string.h" val f : ∀t∈bytes, uint64 ⇒ꜝ { t : bytes } = bzero
val main : {} = let t = array_make 0u64 3u64 1u8; let r = f t 2u64; println_nat (to_nat (u8_to_u64 (array_get t 0u64)))

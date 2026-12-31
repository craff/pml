// Arrays given to C: only read, or changed in place, and then in the result.
include lib.bool
include lib.uint64
include lib.uint8
include lib.int32
include lib.array
include lib.array_ops

type bytes = array⟨uint64,uint8⟩
extern "string.h" val length : bytes ⇒ꜝ uint64 = strlen
extern "string.h" val compare_bytes : bytes ⇒ bytes ⇒ uint64 ⇒ꜝ int32 = memcmp

extern "stdio.h" type file = "FILE *"
extern "stdio.h" val tmpfile : {} ⇒ꜝ file
extern "stdio.h" val rewind : file ⇒ꜝ {}
extern "stdio.h" val c_write : bytes ⇒ uint64 ⇒ uint64 ⇒ file ⇒ꜝ uint64 = fwrite
extern "stdio.h" val c_read : ∀t∈bytes, uint64 ⇒ uint64 ⇒ file ⇒ꜝ { t : bytes ; result : uint64 } = fread

val test : bool ⇒ {} = fun b { if b { print "ok\n" } else { print "error\n" } }

val main : {} =
  let t = [| 72u8, 105u8, 33u8, 0u8 |];
  test (length t =? 3u64);
  let f = tmpfile {};
  test (c_write t 1u64 4u64 f =? 4u64);
  rewind f;
  let r = c_read (array_make 0u64 9u64 7u8) 1u64 10u64 f;
  let u = r.t; let n = r.result;
  test (n =? 4u64);
  test (compare_bytes t u 4u64 =?ᵢ₃₂ 0i32);
  test (length u =? 3u64)

// The same functions of lib read a string and an array of numbers: C can read the string.
include lib.nat
include lib.uint64
include lib.uint8
include lib.array
include lib.index
include lib.array_ops
include lib.string
extern "string.h" val length_from : ∀t∈str, ∀p∈uint64, uint64 = "strlen(t + p)"
extern "string.h" val fill : ∀t∈str, ∀n∈uint64, ∀c∈uint8, {} ⇒ꜝ { t : str } = "memset(t, c, n)"
val test : bool ⇒ {} = fun b { if b { print "ok\n" } else { print "error\n" } }

val rec last : ∀a, nat ⇒ array⟨uint64,a⟩ ⇒ uint64 ⇒ a ⇒ a = fun k t i x {
  case k { 0 → x | S[k] → if inside t i { last k t (i + 1u64) (array_get t i) } else { x } } }
val main : {} =
  let s : str = array_init 0u64 9u64 (fun i { if i =? 5u64 { 0u8 } else { 65u8 +₈ u8_of_u64 i } });
  let t = array_init 2u64 5u64 (fun i { i * 100u64 });
  test (last 20 s 0u64 0u8 =?₈ 74u8); test (last 20 t 2u64 0u64 =? 500u64);
  test (length_from s 1u64 =? 4u64); test (array_size index_u64 t =? 4u64); test (length s =? 10u64);
  let r = fill s 9u64 66u8 {}; let s = r.t; test (last 7 s 0u64 0u8 =?₈ 66u8); test (last 20 s 0u64 0u8 =?₈ 74u8)

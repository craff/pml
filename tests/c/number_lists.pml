// Arrays of all the types of numbers, filled from lists by general functions that also work with other values: C must read the numbers.
include lib.bool
include lib.option
include lib.list
include lib.uint8
include lib.int8
include lib.uint16
include lib.int16
include lib.uint32
include lib.int32
include lib.int64
include lib.float32
include lib.float64
include lib.uint64
include lib.array
include lib.string
include lib.string_print
type numbers⟨a⟩ = array⟨uint64,a⟩
extern "stdint.h" val read_u8 : ∀t∈numbers⟨uint8⟩, ∀n∈uint64, {} ⇒ꜝ int64 = "({ int64_t s = 0; for (uint64_t i = 0; i < n; i++) s = s * 3 + (int64_t)((double)(uint8_t)t[i] * 2); s; })"
extern "stdint.h" val read_i8 : ∀t∈numbers⟨int8⟩, ∀n∈uint64, {} ⇒ꜝ int64 = "({ int64_t s = 0; for (uint64_t i = 0; i < n; i++) s = s * 3 + (int64_t)((double)t[i] * 2); s; })"
extern "stdint.h" val read_u16 : ∀t∈numbers⟨uint16⟩, ∀n∈uint64, {} ⇒ꜝ int64 = "({ int64_t s = 0; for (uint64_t i = 0; i < n; i++) s = s * 3 + (int64_t)((double)t[i] * 2); s; })"
extern "stdint.h" val read_i16 : ∀t∈numbers⟨int16⟩, ∀n∈uint64, {} ⇒ꜝ int64 = "({ int64_t s = 0; for (uint64_t i = 0; i < n; i++) s = s * 3 + (int64_t)((double)t[i] * 2); s; })"
extern "stdint.h" val read_u32 : ∀t∈numbers⟨uint32⟩, ∀n∈uint64, {} ⇒ꜝ int64 = "({ int64_t s = 0; for (uint64_t i = 0; i < n; i++) s = s * 3 + (int64_t)((double)t[i] * 2); s; })"
extern "stdint.h" val read_i32 : ∀t∈numbers⟨int32⟩, ∀n∈uint64, {} ⇒ꜝ int64 = "({ int64_t s = 0; for (uint64_t i = 0; i < n; i++) s = s * 3 + (int64_t)((double)t[i] * 2); s; })"
extern "stdint.h" val read_i64 : ∀t∈numbers⟨int64⟩, ∀n∈uint64, {} ⇒ꜝ int64 = "({ int64_t s = 0; for (uint64_t i = 0; i < n; i++) s = s * 3 + (int64_t)((double)t[i] * 2); s; })"
extern "stdint.h" val read_u64 : ∀t∈numbers⟨uint64⟩, ∀n∈uint64, {} ⇒ꜝ int64 = "({ int64_t s = 0; for (uint64_t i = 0; i < n; i++) s = s * 3 + (int64_t)((double)t[i] * 2); s; })"
extern "stdint.h" val read_f32 : ∀t∈numbers⟨float32⟩, ∀n∈uint64, {} ⇒ꜝ int64 = "({ int64_t s = 0; for (uint64_t i = 0; i < n; i++) s = s * 3 + (int64_t)((double)t[i] * 2); s; })"
extern "stdint.h" val read_f64 : ∀t∈numbers⟨float64⟩, ∀n∈uint64, {} ⇒ꜝ int64 = "({ int64_t s = 0; for (uint64_t i = 0; i < n; i++) s = s * 3 + (int64_t)((double)t[i] * 2); s; })"
// a field next to an integer, and values in blocks
type cell⟨a⟩ = { value : a ; size : uint64 }
val rec #loop fill : ∀a, list⟨a⟩ ⇒ uint64 ⇒ numbers⟨a⟩ ⇒ numbers⟨a⟩ = fun l i t {
  case l { [] → t | x :: l → fill l (i + 1u64) (if inside t i { array_set t i x } else { t }) } }
val of_list : ∀a, a ⇒ list⟨a⟩ ⇒ numbers⟨a⟩ = fun d l { fill l 0u64 (array_make 0u64 4u64 d) }
val rec #loop fill_cells : ∀a, list⟨cell⟨a⟩⟩ ⇒ uint64 ⇒ numbers⟨a⟩ ⇒ numbers⟨a⟩ = fun l i t {
  case l { [] → t | x :: l → fill_cells l (i + x.size) (if inside t i { array_set t i x.value } else { t }) } }
val cells : ∀a, list⟨a⟩ ⇒ list⟨cell⟨a⟩⟩ = fun l { map (fun x { { value = x, size = 1u64 } }) l }
val first : ∀a, numbers⟨a⟩ ⇒ a ⇒ a = fun t d { if inside t 1u64 { array_get t 1u64 } else { d } }
val test : str ⇒ int64 ⇒ int64 ⇒ {} = fun name x y { if x =?ᵢ₆₄ y { {} } else { print "WRONG: "; print_str name; print "\n" } }
val main : {} =
  // the same functions with values that are not numbers
  let c = fill_cells (cells ("b" :: "c" :: [])) 0u64 (array_make 0u64 4u64 "a"); if str_equal (first c "d") "c" { {} } else { print "WRONG\n" };
  let o : numbers⟨option⟨uint64⟩⟩ = of_list None (Some[3u64] :: None :: []); let s : numbers⟨str⟩ = of_list "a" ("b" :: "c" :: []);
  if str_equal (first s "d") "c" { {} } else { print "WRONG\n" }; case first o None { None → {} | Some[_] → print "WRONG\n" };
  let t : numbers⟨uint8⟩ = of_list 7u8 (7u8 :: 200u8 :: []); test "u8" (read_u8 t 5u64 {}) 12116i64;
  let u : numbers⟨uint8⟩ = fill_cells (cells (7u8 :: 200u8 :: [])) 0u64 (array_make 0u64 4u64 7u8); test "u8 cells" (read_u8 u 5u64 {}) 12116i64;
  test "u8 again" (read_u8 (array_set t 4u64 (first t 7u8)) 5u64 {}) 12502i64;
  let t : numbers⟨int8⟩ = of_list 7i8 (7i8 :: -100i8 :: []); test "i8" (read_i8 t 5u64 {}) -4084i64;
  let u : numbers⟨int8⟩ = fill_cells (cells (7i8 :: -100i8 :: [])) 0u64 (array_make 0u64 4u64 7i8); test "i8 cells" (read_i8 u 5u64 {}) -4084i64;
  test "i8 again" (read_i8 (array_set t 4u64 (first t 7i8)) 5u64 {}) -4298i64;
  let t : numbers⟨uint16⟩ = of_list 7u16 (7u16 :: 60000u16 :: []); test "u16" (read_u16 t 5u64 {}) 3241316i64;
  let u : numbers⟨uint16⟩ = fill_cells (cells (7u16 :: 60000u16 :: [])) 0u64 (array_make 0u64 4u64 7u16); test "u16 cells" (read_u16 u 5u64 {}) 3241316i64;
  test "u16 again" (read_u16 (array_set t 4u64 (first t 7u16)) 5u64 {}) 3361302i64;
  let t : numbers⟨int16⟩ = of_list 7i16 (7i16 :: -30000i16 :: []); test "i16" (read_i16 t 5u64 {}) -1618684i64;
  let u : numbers⟨int16⟩ = fill_cells (cells (7i16 :: -30000i16 :: [])) 0u64 (array_make 0u64 4u64 7i16); test "i16 cells" (read_i16 u 5u64 {}) -1618684i64;
  test "i16 again" (read_i16 (array_set t 4u64 (first t 7i16)) 5u64 {}) -1678698i64;
  let t : numbers⟨uint32⟩ = of_list 7u32 (7u32 :: 4000000000u32 :: []); test "u32" (read_u32 t 5u64 {}) 216000001316i64;
  let u : numbers⟨uint32⟩ = fill_cells (cells (7u32 :: 4000000000u32 :: [])) 0u64 (array_make 0u64 4u64 7u32); test "u32 cells" (read_u32 u 5u64 {}) 216000001316i64;
  test "u32 again" (read_u32 (array_set t 4u64 (first t 7u32)) 5u64 {}) 224000001302i64;
  let t : numbers⟨int32⟩ = of_list 7i32 (7i32 :: -2000000000i32 :: []); test "i32" (read_i32 t 5u64 {}) -107999998684i64;
  let u : numbers⟨int32⟩ = fill_cells (cells (7i32 :: -2000000000i32 :: [])) 0u64 (array_make 0u64 4u64 7i32); test "i32 cells" (read_i32 u 5u64 {}) -107999998684i64;
  test "i32 again" (read_i32 (array_set t 4u64 (first t 7i32)) 5u64 {}) -111999998698i64;
  let t : numbers⟨int64⟩ = of_list 7i64 (7i64 :: -9000000000i64 :: []); test "i64" (read_i64 t 5u64 {}) -485999998684i64;
  let u : numbers⟨int64⟩ = fill_cells (cells (7i64 :: -9000000000i64 :: [])) 0u64 (array_make 0u64 4u64 7i64); test "i64 cells" (read_i64 u 5u64 {}) -485999998684i64;
  test "i64 again" (read_i64 (array_set t 4u64 (first t 7i64)) 5u64 {}) -503999998698i64;
  let t : numbers⟨uint64⟩ = of_list 7u64 (7u64 :: 9000000000u64 :: []); test "u64" (read_u64 t 5u64 {}) 486000001316i64;
  let u : numbers⟨uint64⟩ = fill_cells (cells (7u64 :: 9000000000u64 :: [])) 0u64 (array_make 0u64 4u64 7u64); test "u64 cells" (read_u64 u 5u64 {}) 486000001316i64;
  test "u64 again" (read_u64 (array_set t 4u64 (first t 7u64)) 5u64 {}) 504000001302i64;
  let t : numbers⟨float32⟩ = of_list 7f32 (7f32 :: 2.5f32 :: []); test "f32" (read_f32 t 5u64 {}) 1451i64;
  let u : numbers⟨float32⟩ = fill_cells (cells (7f32 :: 2.5f32 :: [])) 0u64 (array_make 0u64 4u64 7f32); test "f32 cells" (read_f32 u 5u64 {}) 1451i64;
  test "f32 again" (read_f32 (array_set t 4u64 (first t 7f32)) 5u64 {}) 1442i64;
  let t : numbers⟨float64⟩ = of_list 7f64 (7f64 :: 2.5f64 :: []); test "f64" (read_f64 t 5u64 {}) 1451i64;
  let u : numbers⟨float64⟩ = fill_cells (cells (7f64 :: 2.5f64 :: [])) 0u64 (array_make 0u64 4u64 7f64); test "f64 cells" (read_f64 u 5u64 {}) 1451i64;
  test "f64 again" (read_f64 (array_set t 4u64 (first t 7f64)) 5u64 {}) 1442i64;
  print "ok\n"

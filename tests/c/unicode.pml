// Some letters of Unicode.
include lib.bool
include lib.uint64
include lib.string
include lib.string_print
include lib.environment
include lib.unicode
val test : bool ⇒ {} = fun b { if b { {} } else { print "WRONG\n" } }
val main : {} =
  // the checker stops at a function of C
  let _ = variable "HOME";
  test (str_equal (category 65u64) "Lu"); test (str_equal (category 233u64) "Ll"); test (str_equal (category 20000u64) "Lo");
  test (str_equal (category 8704u64) "Sm"); test (str_equal (category 888u64) "Cn"); test (str_equal (category 1114111u64) "Cn");
  test (str_equal (category 0u64) "Cc"); test (capital 233u64 =? 201u64); test (small 201u64 =? 233u64); test (capital 201u64 =? 201u64);
  test (capital 255u64 =? 376u64); test (small 937u64 =? 969u64); test (capital 453u64 =? 452u64); test (small 453u64 =? 454u64);
  test (capital 49u64 =? 49u64); test (compose 101u64 770u64 =? 234u64); test (compose 945u64 769u64 =? 940u64); test (compose 113u64 770u64 =? 0u64);
  test (in_word 233u64 && not (in_word 32u64)); print "ok\n"

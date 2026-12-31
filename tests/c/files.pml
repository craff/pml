// Write a file, read it again, and the errors.
include lib.bool
include lib.nat
include lib.uint64
include lib.uint8
include lib.array
include lib.string
include lib.string_print
include lib.int32
include lib.file

val test : bool ⇒ {} = fun b { if b { print "ok\n" } else { print "error\n" } }

val main : {} =
  let name : str = "pml_test_file.txt";
  let s : str = array_init 0u64 99999u64 (fun i { u8_of_u64 (i % 251u64) });
  try fail {
    write_file name "hello\n" fail; test (str_equal (read_file name fail) "hello\n");
    write_file name s fail; test (str_equal (read_file name fail) s);
    write_file name (array_make 1u64 0u64 0u8) fail; test (length (read_file name fail) =? 0u64)
  } with e { print_str (error_name e) };
  try fail { let s = read_file "no such directory/no file" fail; test false }
  with e { test (e.code =?ᵢ₃₂ 2i32); test (0u64 < length (error_name e)) };
  // a zero in a name is refused
  try fail { let s = read_file "pml_test_file.txt\x00abc" fail; test false } with e { test true }

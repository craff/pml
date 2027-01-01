// Create, list, rename and remove files and directories, and the three files that are always open.
include lib.bool
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.int32
include lib.uint8
include lib.array
include lib.string
include lib.string_print
include lib.chars
include lib.file
include lib.directory

val test : bool ⇒ {} = fun b { if b { print "ok\n" } else { print "error\n" } }
val rec mem : str ⇒ list⟨str⟩ ⇒ bool = fun s l { case l { [] → false | x :: l → if str_equal x s { true } else { mem s l } } }
val rec size : list⟨str⟩ ⇒ uint64 = fun l { case l { [] → 0u64 | _ :: l → size l + 1u64 } }

// More names than the first memory of C.
val long : uint64 ⇒ str = fun n { concat ("pml_test_directory/a name that is not short, to fill the memory, and more, and more " :: decimal n :: []) }
val rec many : list⟨uint64⟩ ⇒ (uint64 →ꜝ {}) →ꜝ {} = fun l f { case l { [] → {} | n :: l → f n; many l f } }
val rec below : ∀o, sized64⟨o⟩ ⇒ list⟨uint64⟩ = fun k { case k { 0u64 → [] | k + 1u64 → k.int :: below k } }

val main : {} =
  let d : str = "pml_test_directory"; let a : str = "pml_test_directory/a"; let b : str = "pml_test_directory/b c";
  try fail {
    make_directory d fail; test (is_directory d); test (size (names_in d fail) =? 0u64);
    append_file a "one\n" fail; append_file a "two\n" fail; test (str_equal (read_file a fail) "one\ntwo\n");
    write_file b "x" fail;
    let l = names_in d fail; test (size l =? 2u64 && mem "a" l && mem "b c" l);
    rename a b fail; let l = names_in d fail; test (size l =? 1u64 && mem "b c" l); test (str_equal (read_file b fail) "one\ntwo\n");
    remove_file b fail; test (size (names_in d fail) =? 0u64);
    let all = below (sized 200u64); many all (fun n { write_file (long n) "" fail });
    let l = names_in d fail; test (size l =? 200u64); many all (fun n { remove_file (long n) fail });
    remove_directory d fail; test (not (is_directory d))
  } with e { print_str (error_name e) };
  try fail { let l = names_in "no such directory" fail; test false } with e { test (e.code =?ᵢ₃₂ 2i32) };
  try fail { remove_file "no such file" fail; test false } with e { test (e.code =?ᵢ₃₂ 2i32) };
  try fail { rename "no such file" "another" fail; test false } with e { test (e.code =?ᵢ₃₂ 2i32) };
  try fail { print "o"; write_all (standard_output {}) "k\n" fail; test (number (standard_input {}) =?ᵢ₃₂ 0i32) } with e { print_str (error_name e) }

// Types of C that PML does not know: a file is only given by C, and given to C.
include lib.bool
include lib.int32
include lib.nat
include lib.list

extern "stdio.h" type file = "FILE *"
extern "stdio.h" val tmpfile : {} ⇒ꜝ file
extern "stdio.h" val rewind : file ⇒ꜝ {}
extern "stdio.h" val put_char : int32 ⇒ file ⇒ꜝ int32 = fputc
extern "stdio.h" val get_char : file ⇒ꜝ int32 = fgetc
extern "stdio.h" val close_file : file ⇒ꜝ int32 = fclose

extern "stdlib.h" type quotient = div_t
extern "stdlib.h" val divide : int32 ⇒ int32 ⇒ quotient = div

val test : bool ⇒ {} = fun b { if b { print "ok\n" } else { print "error\n" } }

val rec write : file ⇒ list⟨int32⟩ ⇒ꜝ {} = fun f l { case l { [] → {} | c :: l → let _ = put_char c f; write f l } }
val rec same : file ⇒ list⟨int32⟩ ⇒ꜝ bool = fun f l {
  case l { [] → get_char f =?ᵢ₃₂ -1i32 | c :: l → let d = get_char f; if c =?ᵢ₃₂ d { same f l } else { false } } }

// The files are put in records, lists and functions as the other values.
type named = { name : nat ; file : file }
val open_two : {} ⇒ꜝ list⟨named⟩ = fun _ {
  let a = tmpfile {}; let b = tmpfile {}; { name = 1, file = a } :: { name = 2, file = b } :: [] }
val rec apply : ∀a, (a ⇒ꜝ {}) ⇒ list⟨a⟩ ⇒ꜝ {} = fun f l { case l { [] → {} | x :: l → f x; apply f l } }

val main : {} =
  let l = 80i32 :: 77i32 :: 76i32 :: [];
  let files = open_two {};
  apply (fun f { write f.file l; rewind f.file }) files;
  apply (fun f { test (same f.file l) }) files;
  apply (fun f { test (close_file f.file =?ᵢ₃₂ 0i32) }) files

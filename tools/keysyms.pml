// Writes lib/keysyms.pml from the header of X11 with the symbols of the keyboards, keysymdef.h, which is in the current directory.
include lib.bool
include lib.list
include lib.uint8
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.string
include lib.string_print
include lib.chars
include lib.text
include lib.error
include lib.file

val in_name : char ⇒ bool = fun c { is_digit c || is_lower c || is_upper c || c =?₈ '_' }
// #define XK_eacute 0x00e9  /* U+00E9 LATIN SMALL LETTER E WITH ACUTE */
val read_line : str ⇒ uint64 ⇒ uint64 ⇒ list⟨str⟩ ⇒ list⟨str⟩ = fun t i j l {
  let start = i + 11u64; let end = skip in_name t start; let n = skip is_blank t end;
  if same_from (sized 11u64) t i "#define XK_" && same_from (sized 2u64) t n "0x" {
    let number = read_number 16u64 t (n + 2u64); let comment = part_of t n j; let u = find comment 0u64 "U+";
    // the symbols of the numeric keypad from "*" to "9" have no comment
    let letter = if u < length comment { read_number 16u64 comment (u + 2u64) } else {
      if 65450u64 ≤ number && number ≤ 65465u64 { number - 65408u64 } else { 0u64 } };
    concat (part_of t start end :: " " :: decimal number :: " " :: decimal letter :: "\\n" :: []) :: l
  } else { l } }
val rec #loop read_lines : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ list⟨str⟩ ⇒ list⟨str⟩ = fun k t i l {
  case k {
    0u64     → l
    k + 1u64 → if length t ≤ i { l } else { let j = find t i "\n"; read_lines k t (j + 1u64) (read_line t i j l) } } }
val main : {} =
  try fail {
    let t = read_file "keysymdef.h" fail; let l = read_lines (sized (length t)) t 0u64 [];
    write_file "lib/keysyms.pml" (concat ("// The symbols of the keyboards of X11, written by tools/keysyms.pml.\ninclude lib.string\n\n"
      :: "// The name of each symbol, its number, and its letter in Unicode, or 0.\nval close keysyms : str = \"\\n"
      :: concat (rev l) :: "\"\n" :: [])) fail
  } with e { print_str (error_name e); print "\n" }

// Writes lib/unicode_data.pml from the file UnicodeData.txt of the Unicode consortium, which is in the current directory:
// https://www.unicode.org/Public/UCD/latest/ucd/UnicodeData.txt
include lib.bool
include lib.list
include lib.uint8
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.array
include lib.string
include lib.string_print
include lib.chars
include lib.text
include lib.error
include lib.file

// The fields of a line are separated by ";".
val rec field : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ uint64 = fun k t i {
  case k { 0u64 → i | k + 1u64 → field k t (find t i ";" + 1u64) } }
val code_at : str ⇒ uint64 ⇒ uint64 = fun t i { read_number 16u64 t i }

// A record for the tables: numbers of 3 bytes with the highest one first, written as they are in a program.
val hex_byte : uint64 ⇒ str = fun n { let n = n % 256u64; concat ("\\x" :: of_char (digit (n / 16u64)) :: of_char (digit (n % 16u64)) :: []) }
val three : uint64 ⇒ str = fun n { concat (hex_byte (n / 65536u64) :: hex_byte (n / 256u64) :: hex_byte n :: []) }

// The tables from the last record. [next] is the code that follows the last one, and [sort] is its category.
type tables = { sorts : list⟨str⟩ ; cases : list⟨str⟩ ; pairs : list⟨str⟩ ; next : uint64 ; sort : str ; range : bool }
val cons_if : bool ⇒ str ⇒ list⟨str⟩ ⇒ list⟨str⟩ = fun b s l { if b { s :: l } else { l } }
val read_line : str ⇒ uint64 ⇒ tables ⇒ tables = fun t i r {
  let code = code_at t i; let j = field (sized 2u64) t i; let sort = part_of t j (j + 2u64);
  // the codes that are not in the file have the category Cn
  let hole = not r.range && r.next < code; let before = if hole { "Cn" } else { r.sort };
  let l = cons_if (hole && not (str_equal r.sort "Cn")) (concat (three r.next :: "Cn" :: [])) r.sorts;
  let sorts = cons_if (not (str_equal before sort)) (concat (three code :: sort :: [])) l;
  let p = field (sized 5u64) t i; let u = field (sized 12u64) t i; let v = u + (find t u ";" - u) + 1u64;
  let upper = code_at t u; let lower = code_at t v;
  let l = cons_if (0u64 < upper) (concat (three code :: three upper :: [])) r.cases;
  let cases = cons_if (0u64 < lower) (concat (three code :: three lower :: [])) l;
  let a = code_at t p; let k = find t p " "; let pair = not (at t p =?₈ '<') && 0u64 < a && k < find t p ";";
  let pairs = cons_if pair (concat (three code :: three a :: three (code_at t (k + 1u64)) :: [])) r.pairs;
  { sorts = sorts, cases = cases, pairs = pairs, next = code + 1u64, sort = sort, range = same_from (sized 6u64) t (j - 7u64) "First>" } }
val rec #loop read_lines : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ tables ⇒ tables = fun k t i r {
  case k {
    0u64     → r
    k + 1u64 → if length t ≤ i { r } else { let j = find t i "\n"; read_lines k t (j + 1u64) (read_line t i r) } } }

val table : str ⇒ str ⇒ list⟨str⟩ ⇒ str = fun comment name l {
  concat ("// " :: comment :: "\nval close " :: name :: " : str = \"" :: concat (rev l) :: "\"\n" :: []) }
val main : {} =
  try fail {
    let t = read_file "UnicodeData.txt" fail;
    let r = read_lines (sized (length t)) t 0u64 { sorts = [], cases = [], pairs = [], next = 0u64, sort = "", range = false };
    let last = concat (three r.next :: "Cn" :: []);
    write_file "lib/unicode_data.pml" (concat ("// Tables of Unicode, written by tools/unicode.pml. The codes have 3 bytes.\ninclude lib.string\n"
      :: table "The codes where the category changes, and the new one in 2 letters." "category_table" (last :: r.sorts)
      :: table "Each letter with its capital or small letter." "case_table" r.cases
      :: table "Each letter that is made of two other ones." "pair_table" r.pairs :: [])) fail;
    print_str (decimal (length t)); print " bytes read\n"
  } with e { print_str (error_name e); print "\n" }

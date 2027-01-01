// Tables whose rows and columns have their own types of indexes.
include lib.bool
include lib.nat
include lib.nat_proofs
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.array
include lib.index
include lib.array_part
include lib.vector
include lib.list
include lib.int8
include lib.index
include lib.matrix
include lib.matrix_laws
include lib.table
include lib.string
include lib.string_print
include lib.chars

// The rows from -2 to 3, and the columns from 5 to 8.
val small : frame⟨int8,uint64⟩ =
  { rows = index_i8, top = -2i8, bottom = 3i8, high = {}, cols = index_u64, left = 5u64, right = 8u64, wide = {}, shape = {} }
val number : int8 ⇒ uint64 ⇒ uint64 = fun x y { index_i8.dist -2i8 x * 10u64 + y }
val show_at : table⟨small,uint64⟩ ⇒ row⟨small,int8⟩ ⇒ column⟨small,uint64⟩ ⇒ {} = fun t x y {
  print_str (concat (decimal (table_get small t x y) :: " " :: [])) }
val main : {} =
  let t = table_init small number;
  show_at t (-2i8) 5u64; show_at t (-2i8) 8u64; show_at t 0i8 6u64; show_at t 3i8 5u64; show_at t 3i8 8u64;
  print_str (concat (decimal (array_max t) :: "\n" :: []))

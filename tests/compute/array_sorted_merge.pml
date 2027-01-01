// Merge of arrays with different types of indexes, compared with the merge of the lists.
include lib.bool
include lib.option
include lib.list
include lib.list_merge
include lib.list_sorted
include lib.nat
include lib.order
include lib.uint64
include lib.uint64_order
include lib.int8
include lib.array
include lib.index
include lib.array_ops
include lib.array_list
include lib.array_sorted_merge
include lib.string
include lib.string_print
include lib.chars

val leq_total64 : ∀x y∈uint64, x ≤ y || y ≤ x = fun x y {
  if x ≤ y { qed } else { use not_leq x y {}; qed } }
// Only the number of tens is compared, so we see if the merge is stable.
val by_tens : total_preorder⟨uint64⟩ =
  { cmp   = fun x y { x / 10u64 ≤ y / 10u64 }
  , refl  = fun x { leq_refl64 (x / 10u64) }
  , trans = fun x y z h1 h2 { leq_trans64 (x / 10u64) (y / 10u64) (z / 10u64) {} {} }
  , total = fun x y { leq_total64 (x / 10u64) (y / 10u64) } }

val rec same : list⟨uint64⟩ ⇒ list⟨uint64⟩ ⇒ bool = fun l m {
  case (l, m) { ([], []) → true | (x::l, y::m) → if x =? y { same l m } else { false } | ([], _::_) → false | (_::_, []) → false } }
val run : ∀i j, indexes⟨i⟩ ⇒ indexes⟨j⟩ ⇒ array⟨i,uint64⟩ ⇒ array⟨j,uint64⟩ ⇒ i ⇒ {} = fun ix jx s t q {
  case (try fail { some (array_merge ix jx by_tens s t q fail) } with _ { None }) {
    None    → print "no room\n"
    Some[u] →
      array_iter ix (fun x { print_str (concat (decimal x :: " " :: [])) }) u;
      let l = merge by_tens (array_to_list ix s) (array_to_list jx t); let first = first_index ix u q;
      if same l (array_to_list ix u) && (ix.leq first q && ix.leq q first) { print "ok\n" } else { print "error\n" } } }

// The [n + 1] elements after the index -4 or 7, or none.
val bytes : uint64 ⇒ uint64 ⇒ array⟨int8,uint64⟩ = fun n step {
  index_i8.init -4i8 (index_i8.shift -4i8 n) (fun k { index_i8.dist -4i8 k * step + 1u64 }) }
val words : uint64 ⇒ uint64 ⇒ array⟨uint64,uint64⟩ = fun n step { index_u64.init 7u64 (7u64 + n) (fun k { (k - 7u64) * step + 2u64 }) }
val no_word : array⟨uint64,uint64⟩ = index_u64.init 2u64 1u64 (fun k { k })
val no_byte : array⟨int8,uint64⟩ = index_i8.init 2i8 1i8 (fun k { 0u64 })
val _ : {} = delim {
  run index_i8 index_u64 (bytes 6u64 5u64) (words 9u64 4u64) -128i8;
  run index_u64 index_i8 (words 9u64 4u64) (bytes 6u64 5u64) 3u64;
  run index_i8 index_u64 (bytes 0u64 5u64) (words 0u64 4u64) 126i8;
  run index_i8 index_u64 (bytes 0u64 5u64) (words 0u64 4u64) 127i8;
  run index_i8 index_u64 (bytes 0u64 5u64) (words 3u64 1u64) 123i8;
  run index_i8 index_u64 (bytes 0u64 5u64) (words 3u64 1u64) 124i8;
  run index_i8 index_u64 (bytes 2u64 9u64) no_word 125i8;
  run index_i8 index_u64 (bytes 2u64 9u64) no_word 126i8;
  run index_i8 index_u64 no_byte (words 2u64 9u64) 125i8;
  run index_i8 index_u64 no_byte (words 2u64 9u64) 126i8;
  run index_i8 index_u64 no_byte no_word 127i8 }

// The same with several tasks: the arrays must be sorted.
val run_tasks : ∀i j, nat ⇒ indexes⟨i⟩ ⇒ indexes⟨j⟩ ⇒ array⟨i,uint64⟩ ⇒ array⟨j,uint64⟩ ⇒ i ⇒ {} = fun tasks ix jx s t q {
  let ls = array_to_list ix s; let lt = array_to_list jx t;
  if sorted by_tens ls && sorted by_tens lt {
    case (try fail { some (array_par_merge tasks ix jx by_tens s t q {} {} fail) } with _ { None }) {
      None    → print "no room\n"
      Some[u] → if same (merge by_tens ls lt) (array_to_list ix u) { print "ok\n" } else { print "error\n" } }
  } else { print "not sorted\n" } }
val all_tasks : uint64 ⇒ uint64 ⇒ uint64 ⇒ uint64 ⇒ {} = fun n m a b {
  let s = words n a; let t = words m b; let u = bytes (m % 120u64) b;
  run_tasks 0 index_u64 index_u64 s t 0u64; run_tasks 1 index_u64 index_u64 s t 5u64; run_tasks 3 index_u64 index_u64 t s 0u64;
  run_tasks 4 index_u64 index_i8 s u 1u64 }
val _ : {} = delim {
  all_tasks 100u64 80u64 3u64 4u64; all_tasks 300u64 20u64 1u64 30u64; all_tasks 7u64 9u64 2u64 2u64; all_tasks 15u64 0u64 1u64 1u64;
  all_tasks 200u64 200u64 0u64 0u64; all_tasks 50u64 50u64 1u64 1000u64;
  run_tasks 2 index_i8 index_u64 (bytes 60u64 2u64) (words 90u64 1u64) -100i8;
  run_tasks 2 index_i8 index_u64 (bytes 60u64 2u64) (words 90u64 1u64) 0i8;
  run_tasks 2 index_i8 index_u64 no_byte (words 90u64 1u64) 0i8 }

// Sort with several tasks: the list of the result is the sorted list.
include lib.bool
include lib.option
include lib.nat
include lib.list
include lib.list_insert_sort
include lib.order
include lib.uint64
include lib.uint64_order
include lib.int8
include lib.array
include lib.index
include lib.array_ops
include lib.array_list
include lib.array_par_sort
include lib.string
include lib.string_print
include lib.chars

val leq_total64 : ∀x y∈uint64, x ≤ y || y ≤ x = fun x y {
  if x ≤ y { qed } else { use not_leq x y {}; qed } }
val by_value : total_preorder⟨uint64⟩ =
  { cmp = fun x y { x ≤ y }, refl = leq_refl64, trans = leq_trans64, total = leq_total64 }
// Only the number of tens is compared, so we see if the sort is stable.
val by_tens : total_preorder⟨uint64⟩ =
  { cmp   = fun x y { x / 10u64 ≤ y / 10u64 }
  , refl  = fun x { leq_refl64 (x / 10u64) }
  , trans = fun x y z h1 h2 { leq_trans64 (x / 10u64) (y / 10u64) (z / 10u64) {} {} }
  , total = fun x y { leq_total64 (x / 10u64) (y / 10u64) } }


val rec same : list⟨uint64⟩ ⇒ list⟨uint64⟩ ⇒ bool = fun l m {
  case (l, m) { ([], []) → true | (x::l, y::m) → if x =? y { same l m } else { false } | ([], _::_) → false | (_::_, []) → false } }
val run : ∀i, nat ⇒ indexes⟨i⟩ ⇒ total_preorder⟨uint64⟩ ⇒ array⟨i,uint64⟩ ⇒ {} = fun tasks ix o t {
  let i such that ix : indexes⟨i⟩; let r : option⟨array⟨i,uint64⟩⟩ = try fail { some (array_par_sort tasks ix o t fail) } with _ { None };
  case r {
    None    → print "too big\n"
    Some[u] →
      let l = array_to_list ix u;
      if array_size ix u ≤ 12u64 { array_iter ix (fun x { print_str (concat (decimal x :: " " :: [])) }) u } else { {} };
      if same (isort o (array_to_list ix t)) l { print "ok\n" } else { print "error\n" } } }
val mix : uint64 ⇒ uint64 = fun i { (i * 37u64 + 11u64) % 101u64 }
val words : uint64 ⇒ array⟨uint64,uint64⟩ = fun n { index_u64.init 3u64 (n + 2u64) mix }
val bytes : uint64 ⇒ array⟨int8,uint64⟩ = fun n { index_i8.init -100i8 (index_i8.shift -101i8 n) (fun k { mix (index_i8.dist -100i8 k) }) }
val _ : {} = delim {
  run 0 index_u64 by_tens (words 0u64); run 2 index_u64 by_value (words 1u64); run 2 index_u64 by_value (words 2u64); run 3 index_u64 by_tens (words 12u64);
  run 0 index_u64 by_tens (words 100u64); run 1 index_u64 by_tens (words 100u64); run 3 index_u64 by_value (words 150u64); run 5 index_u64 by_tens (words 201u64);
  run 3 index_i8 by_tens (bytes 1u64); run 2 index_i8 by_value (bytes 11u64); run 4 index_i8 by_tens (bytes 200u64) }

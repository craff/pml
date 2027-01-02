// Stable sort of arrays, with a proof that the result is the sorted list of the elements.
include lib.bool
include lib.nat
include lib.nat_proofs
include lib.order
include lib.uint64
include lib.uint64_order
include lib.int64
include lib.int32
include lib.array
include lib.index
include lib.array_stable_sort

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

val rec digits : nat ⇒ uint64 ⇒ {} = fun k n {
  case k { Zero → {} | S[k] →
    if n / 10u64 =? 0u64 { {} } else { digits k (n / 10u64) };
    let d = n % 10u64;
    if d =? 0u64 { print "0" } else { if d =? 1u64 { print "1" } else {
    if d =? 2u64 { print "2" } else { if d =? 3u64 { print "3" } else {
    if d =? 4u64 { print "4" } else { if d =? 5u64 { print "5" } else {
    if d =? 6u64 { print "6" } else { if d =? 7u64 { print "7" } else {
    if d =? 8u64 { print "8" } else { print "9" } } } } } } } } } }
}
val rec show_from : ∀i, ∀ix∈indexes⟨i⟩, nat ⇒ array⟨i,uint64⟩ ⇒ i ⇒ {} = fun ix k t i {
  case k { Zero → print "\n"
         | S[k] → if inside t i { digits 5 (array_get t i); print " ";
                                  show_from ix k t (ix.shift i 1u64) } else { print "\n" } }
}
val show_all : ∀i, ∀ix∈indexes⟨i⟩, array⟨i,uint64⟩ ⇒ {} = fun ix t {
  show_from ix 60 t (array_min t) }
close digits show_all stable_sort
val mix : uint64 ⇒ uint64 = fun i { (i * 37u64 + 11u64) % 101u64 }
val test : uint64 ⇒ {} = fun n {
  let t = array_init 1u64 n mix;
  show_all index_u64 (stable_sort index_u64 by_value t);
  show_all index_u64 (stable_sort index_u64 by_tens t);
  show_all index_u64 t }
val _ : {} = test 0u64; test 1u64; test 2u64; test 5u64; test 6u64; test 23u64; test 50u64
val u : array⟨int32,uint64⟩ = [| -3i32 : 9u64, 7u64, 8u64, 1u64, 3u64, 2u64, 7u64, 5u64 |]
val _ : {} = show_all index_i32 (stable_sort index_i32 by_value u); show_all index_i32 u

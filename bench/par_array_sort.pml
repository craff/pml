// Sort of arrays of 2^22 machine integers, with the parallel sort of lib/array_par_sort.pml.
include lib.bool
include lib.nat
include lib.option
include lib.order
include lib.uint64
include lib.uint64_order
include lib.array
include lib.index
include lib.array_par_sort
include lib.error

val leq_total64 : ∀x y∈uint64, x ≤ y || y ≤ x = fun x y {
  if x ≤ y { qed } else { use not_leq x y {}; qed } }
val by_value : total_preorder⟨uint64⟩ =
  { cmp = fun x y { x ≤ y }, refl = leq_refl64, trans = leq_trans64, total = leq_total64 }

type table = array⟨uint64,uint64⟩
val steps : nat = to_nat 1024u64
val rounds : nat = to_nat 4096u64

close to_nat steps rounds array_par_sort

val par_sort : table ⇒ table = fun t {
  let r : option⟨table⟩ = try fail { some (array_par_sort 6 index_u64 by_value t fail) } with _ { None };
  case r { None → t | Some[u] → u } }

val rec hash : nat ⇒ nat ⇒ table ⇒ uint64 ⇒ uint64 ⇒ uint64 = fun n m t i acc {
  case m {
    Zero → case n { Zero → acc | S[n] → hash n steps t i acc }
    S[m] → if inside t i {
             hash n m t (i + 1u64) ((acc * 31u64 + array_get t i) % 1099511627776u64) }
           else { acc }
  }
}
val rec print_digits : nat ⇒ uint64 ⇒ {} = fun k n {
  case k {
    Zero → {}
    S[k] → if n =? 0u64 { {} } else {
      print_digits k (n / 2u64);
      if n % 2u64 =? 0u64 { print "0" } else { print "1" } }
  }
}
close par_sort hash print_digits

// Sort n arrays.
val rec loop : nat ⇒ uint64 ⇒ uint64 ⇒ uint64 = fun n x acc {
  case n {
    Zero → acc
    S[n] →
      let t = array_init 0u64 4194303u64 (fun i { ((i * i + x) * 7654321u64) % 4194301u64 });
      loop n (x + 1234u64) (hash rounds 0 (par_sort t) 0u64 acc)
  }
}
close loop
val main : {} = print_digits 64 (loop 3 1u64 0u64); print "\n"

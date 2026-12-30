// The stable sort of OCaml, with its proof.
include lib.bool
include lib.nat
include lib.nat_proofs
include lib.order
include lib.uint64
include lib.uint64_order
include lib.uint64_rec
include lib.array
include lib.index
include lib.array_stable_sort

val leq_total64 : ∀x y∈uint64, x ≤ y || y ≤ x = fun x y {
  if x ≤ y { qed } else { use not_leq x y {}; qed } }
val by_value : total_preorder⟨uint64⟩ =
  { cmp = fun x y { x ≤ y }, refl = leq_refl64, trans = leq_trans64, total = leq_total64 }

val rec print_digits : nat ⇒ uint64 ⇒ {} = fun k n {
  case k {
    Zero → {}
    S[k] → if n =? 0u64 { {} } else {
      print_digits k (n / 2u64);
      if n % 2u64 =? 0u64 { print "0" } else { print "1" } }
  }
}
close print_digits to_nat stable_sort
val rec #loop hash : ∀o, sized64⟨o⟩ ⇒ array⟨uint64,uint64⟩ ⇒ uint64 ⇒ uint64 ⇒ uint64 = fun k t i acc {
  if inside t i {
    let acc = (acc * 31u64 + array_get t i) % 1099511627776u64;
    case k { 0u64 → acc | l + 1u64 → hash l t (i + 1u64) acc }
  } else { acc }
}
val rec loop : nat ⇒ uint64 ⇒ uint64 ⇒ uint64 = fun k x acc {
  case k {
    Zero → acc
    S[k] → let t = array_init 0u64 999999u64 (fun i { (i * x + 7u64 * (i / 3u64)) % 1000003u64 });
           loop k (x + 1234u64) (hash (sized 999999u64) (stable_sort index_u64 by_value t) 0u64 acc)
  }
}
close hash loop
val _ : {} = print_digits 64 (loop 10 7654321u64 0u64); print "\n"

// Merge sort of arrays of 2^22 machine integers. The pieces are sorted in parallel with
// the sort of lib/array_stable_sort.pml, and then merged two by two in new arrays.
include lib.bool
include lib.nat
include lib.order
include lib.uint64
include lib.uint64_order
include lib.array
include lib.index
include lib.array_stable_sort

val leq_total64 : ∀x y∈uint64, x ≤ y || y ≤ x = fun x y {
  if x ≤ y { qed } else { use not_leq x y {}; qed } }
val by_value : total_preorder⟨uint64⟩ =
  { cmp = fun x y { x ≤ y }, refl = leq_refl64, trans = leq_trans64, total = leq_total64 }

type table = array⟨uint64,uint64⟩
val get : table ⇒ uint64 ⇒ uint64 = fun t i {
  if inside t i { array_get t i } else { 0u64 } }

// Merge a from i and b from j in t. The loops stop after 1024 n + m steps, for
// termination.
val steps : nat = to_nat 1024u64
val rounds : nat = to_nat 4096u64
val rec merge_from : nat ⇒ nat ⇒ table ⇒ table ⇒ table ⇒ uint64 ⇒ uint64 ⇒ table =
  fun n m a b t i j {
    case m {
      Zero → case n { Zero → t | S[n] → merge_from n steps a b t i j }
      S[m] →
        let k = i + j;
        if inside t k {
          if inside a i && (if inside b j { get a i ≤ get b j } else { true }) {
            merge_from n m a b (array_update t k (get a i)) (i + 1u64) j
          } else {
            merge_from n m a b (array_update t k (get b j)) i (j + 1u64)
          }
        } else { t }
    }
  }

close to_nat steps rounds merge_from stable_sort

// Sort the size elements of t from the index i.
val rec par_sort : nat ⇒ table ⇒ uint64 ⇒ uint64 ⇒ table = fun d t i size {
  case d {
    Zero → stable_sort index_u64 by_value (array_init 0u64 (size - 1u64) (fun j { get t (i + j) }))
    S[d] →
      let half = size / 2u64;
      let a = parallel { par_sort d t i half };
      let b = par_sort d t (i + half) half;
      merge_from rounds 0 (force a) b (array_make 0u64 (size - 1u64) 0u64) 0u64 0u64
  }
}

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
      loop n (x + 1234u64) (hash rounds 0 (par_sort 6 t 0u64 4194304u64) 0u64 acc)
  }
}
close loop
val main : {} = print_digits 64 (loop 3 1u64 0u64); print "\n"

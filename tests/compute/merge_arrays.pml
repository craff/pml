// Merge of two arrays, whose first index is not always 0.
include lib.bool
include lib.nat
include lib.uint64
include lib.array
include lib.index
include lib.array_ops
include examples.merge_arrays
include tests.compute.print

val show_all : ∀a, (a ⇒ nat) ⇒ array⟨uint64,a⟩ ⇒ {} = fun f t {
  array_iter index_u64 (fun x { print_nat (f x); print " " }) t; print "\n" }
val less : uint64 ⇒ uint64 ⇒ bool = fun x y { x ≤ y }
val evens : array⟨uint64,uint64⟩ = array_init 3u64 8u64 (fun i { 2u64 * i })
val odds : array⟨uint64,uint64⟩ = array_init 1u64 9u64 (fun i { 2u64 * i + 1u64 })
val none : array⟨uint64,uint64⟩ = array_make 2u64 1u64 0u64
val _ : {} = delim {
  show_all to_nat (merge less evens odds); show_all to_nat (merge less odds evens);
  show_all to_nat (merge less evens none); show_all to_nat (merge less none evens) }

// Equal elements: the ones of the first array come first.
type item = {key : nat; src : nat}
val item_leq : item ⇒ item ⇒ bool = fun x y { x.key ≤ₙ y.key }
val items : nat ⇒ array⟨uint64,item⟩ = fun n {
  array_init 0u64 6u64 (fun i { {key = to_nat (i / 2u64), src = n} }) }
val code : item ⇒ nat = fun x { 10 *ₙ x.key +ₙ x.src }
val _ : {} = delim {
  show_all code (merge item_leq (items 1) (items 2)) }

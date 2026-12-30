// Parallel merge of two arrays, which are not always of the same size.
include lib.bool
include lib.nat
include lib.uint64
include lib.array
include lib.index
include lib.array_ops
include examples.par_merge
include tests.compute.print

val show_all : array⟨uint64,uint64⟩ ⇒ {} = fun t {
  let f = fun x { print_nat (to_nat x); print " " };
  array_iter index_u64 f t; print "\n" }
val less : uint64 ⇒ uint64 ⇒ bool = fun x y { x ≤ y }
val evens : uint64 ⇒ array⟨uint64,uint64⟩ = fun n { array_init 3u64 n (fun i { 2u64 * i }) }
val odds : uint64 ⇒ array⟨uint64,uint64⟩ = fun n { array_init 1u64 n (fun i { 2u64 * i + 1u64 }) }
val _ : {} = delim {
  show_all (par_merge 2 less (evens 9u64) (odds 6u64));
  show_all (par_merge 3 less (odds 9u64) (evens 4u64));
  show_all (par_merge 5 less (evens 4u64) (odds 2u64));
  show_all (par_merge 2 less (evens 2u64) (odds 4u64));
  show_all (par_merge 3 less (evens 40u64) (odds 60u64));
  show_all (par_merge 2 less (evens 12u64) (array_make 0u64 5u64 9u64)) }

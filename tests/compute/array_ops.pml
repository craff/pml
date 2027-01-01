// Iteration and comparison of arrays with different types of indexes.
include lib.bool
include lib.comparison
include lib.nat
include lib.uint64
include lib.int8
include lib.array
include lib.index
include lib.array_ops
include tests.compute.print

val show_cmp : cmp ⇒ {} = fun c { case c { Ls → print "<" | Eq → print "=" | Gr → print ">" } }
val compare : uint64 ⇒ uint64 ⇒ cmp = fun a b { if a < b { Ls } else { if b < a { Gr } else { Eq } } }
val bytes : int8 ⇒ int8 ⇒ array⟨int8,uint64⟩ = fun lo hi { index_i8.init lo hi (fun k { index_i8.dist lo k }) }
val words : uint64 ⇒ array⟨uint64,uint64⟩ = fun hi { index_u64.init 1u64 hi (fun k { k - 1u64 }) }
val against : array⟨int8,uint64⟩ ⇒ uint64 ⇒ {} = fun t n {
  let u = words n; show_cmp (array_compare index_i8 index_u64 compare t u);
  if array_equal index_i8 index_u64 compare t u { print "+ " } else { print "- " } }
val _ : {} = delim {
  let t = bytes -128i8 127i8; print_nat (array_fold index_i8 (fun n x { S[n] }) 0 t); print "\n";
  array_iter index_i8 (fun x { print_nat (to_nat x); print " " }) (bytes -3i8 2i8); print "\n";
  against t 255u64; against t 256u64; against t 257u64; against t 0u64;
  against (bytes 1i8 0i8) 0u64; against (bytes 1i8 0i8) 1u64; print "\n" }
// The sum of the indexes, all of them for the last one, and nothing when the first one is after the last one.
val distances : int8 ⇒ int8 ⇒ nat = fun lo hi { index_fold index_i8 lo hi (fun n k { n +ₙ to_nat (index_i8.dist lo k) }) 0 }
val _ : {} = print_nat (distances -2i8 3i8); print " "; print_nat (distances 3i8 -2i8); print " "; print_nat (distances -128i8 127i8); print "\n"

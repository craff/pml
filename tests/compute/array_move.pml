// Move all the regions of small arrays, and compare each element with the law [move_get].
include lib.bool
include lib.nat
include lib.uint64
include lib.uint64_rec
include lib.uint8
include lib.int8
include lib.array
include lib.index
include lib.array_ops
include lib.array_move
include tests.compute.print

val bytes : int8 ⇒ int8 ⇒ array⟨int8,uint8⟩ = fun lo hi { index_i8.init lo hi (fun k { u8_of_u64 (index_i8.dist lo k) }) }
val lists : uint64 ⇒ uint64 ⇒ array⟨uint64,nat⟩ = fun lo hi { index_u64.init lo hi (fun k { to_nat (k - lo) }) }
val rec sum_to : ∀o, sized64⟨o⟩ ⇒ (uint64 ⇒ nat) ⇒ nat = fun k f {
  case k { 0u64 → f 0u64 | l + 1u64 → f k.int +ₙ sum_to l f } }

// The number of the element that must be at the distance [n], among [size + 1] ones.
val expected : uint64 ⇒ uint64 ⇒ uint64 ⇒ uint64 ⇒ uint64 ⇒ uint64 = fun size p q d n {
  if p + d ≤ size && q + d ≤ size { if q ≤ n && n ≤ q + d { p + (n - q) } else { n } } else { n } }

// The number of errors for all the moves in an array of [size + 1] elements.
val errors : ∀i a, indexes⟨i⟩ ⇒ ({} ⇒ array⟨i,a⟩) ⇒ (a ⇒ nat) ⇒ uint64 ⇒ nat = fun ix make number size {
  let k = sized size;
  sum_to k (fun p { sum_to k (fun q { sum_to k (fun d {
    let t = make {}; let lo = array_min t; let t = array_move ix t (ix.shift lo p) (ix.shift lo q) d;
    sum_to k (fun n {
      let m = ix.shift lo n;
      if inside t m { if nat_eq (number (array_get t m)) (to_nat (expected size p q d n)) { 0 } else { 1 } } else { 1 } })
  }) }) }) }

val show_all : array⟨int8,uint8⟩ ⇒ {} = fun t { array_iter index_i8 (fun x { print_nat (to_nat (u8_to_u64 x)); print " " }) t; print "\n" }
val _ : {} = delim {
  show_all (array_move index_i8 (bytes -5i8 4i8) -5i8 -3i8 4u64);
  show_all (array_move index_i8 (bytes -5i8 4i8) -3i8 -5i8 4u64);
  show_all (array_move index_i8 (bytes -5i8 4i8) 0i8 1i8 4u64);
  print_nat (errors index_i8 (fun _ { bytes -5i8 2i8 }) (fun x { to_nat (u8_to_u64 x) }) 7u64); print "\n";
  print_nat (errors index_i8 (fun _ { bytes 127i8 127i8 }) (fun x { to_nat (u8_to_u64 x) }) 0u64); print "\n";
  print_nat (errors index_u64 (fun _ { lists 3u64 9u64 }) (fun x { x }) 6u64); print "\n" }

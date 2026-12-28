// Search and maximum in small arrays.
include lib.bool
include lib.nat
include lib.comparison
include lib.uint64
include lib.uint64_order
include lib.array
include lib.array_search
include tests.compute.print

val t : array⟨uint64⟩ = [| 3u64, 19u64, 4u64, 19u64, 7u64 |]
val _ : {} = println_nat (to_nat (maximum order64 t {}).i)

val e : array⟨uint64⟩ = array_make 2u64 9u64 5u64
val e_sorted : sorted⟨order64,e⟩ = fun i j h {
  use inside_make 2u64 9u64 5u64 i; use inside_make 2u64 9u64 5u64 j;
  if 2u64 ≤ i { if 2u64 ≤ j {
    use get_make 2u64 9u64 5u64 i; use get_make 2u64 9u64 5u64 j;
    leq_le (array_get e i) (array_get e j) {}
  } else { ✂ } } else { ✂ }
}
val test : uint64 ⇒ {} = fun x {
  case search order64 e e_sorted x { Found[i] → println_nat (to_nat i) | Absent[_] → print "-\n" }
}
val _ : {} = test 4u64; test 5u64; test 6u64

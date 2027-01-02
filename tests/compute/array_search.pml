// Search and maximum in small arrays.
include lib.bool
include lib.nat
include lib.comparison
include lib.uint64
include lib.uint64_order
include lib.array
include lib.index
include lib.int32
include lib.int64
include lib.array_search
include tests.compute.print

val t : array⟨uint64,uint64⟩ = [| 3u64, 19u64, 4u64, 19u64, 7u64 |]
val _ : {} = println_nat (to_nat (maximum index_u64 order64 t {}).k)

val e : array⟨uint64,uint64⟩ = array_make 2u64 9u64 5u64
val e_sorted : sorted⟨uint64,index_u64,order64,e⟩ = fun i j h {
  use inside_make 2u64 9u64 5u64 i; use inside_make 2u64 9u64 5u64 j;
  if 2u64 ≤ i { if 2u64 ≤ j {
    use get_make 2u64 9u64 5u64 i; use get_make 2u64 9u64 5u64 j;
    leq_le (array_get e i) (array_get e j) {}
  } else { ✂ } } else { ✂ }
}
val test : uint64 ⇒ {} = fun x {
  case search index_u64 order64 e e_sorted x { Found[i] → println_nat (to_nat i) | Absent[_] → print "-\n" }
}
val _ : {} = test 4u64; test 5u64; test 6u64

// The same functions with signed indexes.
val u : array⟨int32,uint64⟩ = [| -2i32 : 3u64, 19u64, 4u64, 27u64, 7u64 |]
val _ : {} = println_nat (to_nat (i64_to_u64 (i32_to_i64 (maximum index_i32 order64 u {}).k)))
val five : uint64 ⇒ uint64 = fun x { 5u64 }
val fives : array⟨int32,uint64⟩ ⇒ array⟨int32,uint64⟩ = fun t { array_map five t }
val fives_sorted : ∀t∈array⟨int32,uint64⟩, sorted⟨int32,index_i32,order64,fives t⟩ =
  fun t k l h {
    use inside_map five t k; use inside_map five t l;
    use get_map five t k; use get_map five t l; qed }
val test32 : uint64 ⇒ {} = fun x {
  case search index_i32 order64 (fives u) (fives_sorted u) x {
    Found[k] → if k =?ᵢ₃₂ -2i32 { print "first\n" } else { print "other\n" } | Absent[_] → print "-\n" }
}
val _ : {} = test32 4u64; test32 5u64; test32 6u64

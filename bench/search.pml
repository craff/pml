// Search by dichotomy and maximum in arrays, with their proofs.
include lib.bool
include lib.nat
include lib.comparison
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.array
include lib.index
include lib.array_search

val rec print_digits : nat ⇒ uint64 ⇒ {} = fun k n {
  case k {
    Zero → {}
    S[k] → if n =? 0u64 { {} } else {
      print_digits k (n / 2u64);
      if n % 2u64 =? 0u64 { print "0" } else { print "1" } }
  }
}
close print_digits to_nat search maximum

val id_array : ∀hi∈uint64, array⟨uint64,uint64⟩ = fun hi { array_init 0u64 hi (fun i { i }) }
val id_sorted : ∀hi∈uint64, sorted⟨uint64,index_u64,order64, id_array hi⟩ =
  fun hi i j h {
    let f : between⟨0u64,hi⟩ ⇒ uint64 = fun i { i };
    use inside_init 0u64 hi f i; use inside_init 0u64 hi f j;
    if 0u64 ≤ i { if 0u64 ≤ j {
      use get_init 0u64 hi f i; use get_init 0u64 hi f j;
      leq_le (array_get (id_array hi) i) (array_get (id_array hi) j) {}
    } else { ✂ } } else { ✂ }
  }
close id_array

// The integers of OCaml have 63 bits: we compute with 62 bits in both programs.
val mask : uint64 ⇒ uint64 = fun x { x % 4611686018427387904u64 }
// Random numbers. One half of them is in the array.
val next : uint64 ⇒ uint64 = fun x { (x * 1664525u64 + 1013904223u64) % 4294967296u64 }

val rec searches : ∀t∈array⟨uint64,uint64⟩, sorted⟨uint64,index_u64,order64,t⟩ ⇒ nat ⇒ uint64 ⇒ uint64 ⇒ uint64 =
  fun t h n x acc {
    case n {
      Zero → acc
      S[n] → let y = x % 2000000u64;
             case search index_u64 order64 t h y {
               Found[k]  → searches t h n (next x) (mask (acc * 31u64 + k))
               Absent[_] → searches t h n (next x) (mask (acc + 1u64)) }
    }
  }
val rec maximums : nat ⇒ uint64 ⇒ uint64 ⇒ uint64 = fun n x acc {
  case n {
    Zero → acc
    S[n] →
      let t = array_init 0u64 999999u64 (fun i { (i * x) % 1048576u64 });
      if array_min t ≤ array_max t {
        maximums n (next x) (mask (acc * 31u64 + (maximum index_u64 order64 t {}).k))
      } else { acc }
  }
}
close searches maximums
val _ : {} = let hi = 999999u64;
  print_digits 64 (searches (id_array hi) (id_sorted hi) (to_nat 3000000u64) 1u64 0u64); print "\n"
val _ : {} = print_digits 64 (maximums (to_nat 200u64) 1u64 0u64); print "\n"

// Arrays where the type of the elements is known when compiling: each part of this
// program has its own primitives.
include lib.bool
include lib.nat
include lib.uint64
include lib.int32
include lib.uint8

val rec digits : nat ⇒ uint64 ⇒ {} = fun k n {
  case k {
    Zero → {}
    S[k] → if n =? 0u64 { {} } else {
      digits k (n / 2u64); if n % 2u64 =? 0u64 { print "0" } else { print "1" } }
  }
}
val show_u64 : uint64 ⇒ {} = fun n { print "b"; digits 64 n; print " " }

// Booleans: one bit for each element, and indexes of type int32.
type bits = primitive⟨int32_array, bool⟩
val bits_make : int32 ⇒ int32 ⇒ bool ⇒ bits = primitive int32_array_make
val bits_in : bits ⇒ int32 ⇒ bool = primitive int32_array_in
val bits_get : ∀t∈bits, (∃i, i∈(int32 | bits_in t i)) ⇒ bool = primitive int32_array_get
val bits_set : ∀t∈bits, (∃i, i∈(int32 | bits_in t i)) ⇒ bool ⇒ bits = primitive int32_array_set
val rec bits_show : nat ⇒ bits ⇒ int32 ⇒ {} = fun k t i {
  case k {
    Zero → print "\n"
    S[k] → if bits_in t i { if bits_get t i { print "1" } else { print "0" } }
           else { print "." };
           bits_show k t (i +ᵢ₃₂ 1i32)
  }
}
val b : bits = bits_make -20i32 20i32 false
val b2 : bits = bits_set (bits_set b -3i32 true) 20i32 true
val _ : {} = bits_show 45 b -22i32
val _ : {} = bits_show 45 b2 -22i32

// Bytes.
type bytes = primitive⟨uint64_array, uint8⟩
val bytes_init : (uint64 ⇒ uint8) ⇒ bytes = fun f { primitive uint64_array_init 0u64 19u64 f }
val bytes_in : bytes ⇒ uint64 ⇒ bool = primitive uint64_array_in
val bytes_get : ∀t∈bytes, (∃i, i∈(uint64 | bytes_in t i)) ⇒ uint8 =
  primitive uint64_array_get
val bytes_map : (uint8 ⇒ uint8) ⇒ bytes ⇒ bytes = primitive uint64_array_map
val to8 : uint64 ⇒ uint8 = primitive uint64_to_uint8
val of8 : uint8 ⇒ uint64 = primitive uint8_to_uint64
val rec sum : nat ⇒ uint64 ⇒ uint64 ⇒ bytes ⇒ uint64 = fun k i acc t {
  case k { Zero → acc
         | S[k] → if bytes_in t i { sum k (i + 1u64) (acc * 3u64 + of8 (bytes_get t i)) t }
                  else { acc } }
}
val bs : bytes = bytes_init (fun i { to8 (i * 100u64) })
val _ : {} = show_u64 (sum 30 0u64 0u64 bs)
val _ : {} = show_u64 (sum 30 0u64 0u64 (bytes_map (fun x { x +₈ x }) bs)); print "\n"

// From an array of integers to an array of blocks.
type nats = primitive⟨uint64_array, nat⟩
val nats_of : bytes ⇒ nats = fun t {
  primitive uint64_array_map (fun x { if (x : uint8) =?₈ 0u8 { 3 } else { 2 } }) t }
val nats_in : nats ⇒ uint64 ⇒ bool = primitive uint64_array_in
val nats_get : ∀t∈nats, (∃i, i∈(uint64 | nats_in t i)) ⇒ nat =
  primitive uint64_array_get
val _ : {} = let t = nats_of bs;
  if nats_in t 0u64 { println_nat (nats_get t 0u64) } else { {} };
  if nats_in t 1u64 { println_nat (nats_get t 1u64) } else { {} };
  if nats_in t 20u64 { println_nat (nats_get t 20u64) } else { {} }

// Integers and other values in the same array: the integers are put in blocks.
type any = ∃a:ο, a
type anys = primitive⟨uint64_array, any⟩
val anys_in : anys ⇒ uint64 ⇒ bool = primitive uint64_array_in
val anys_get : ∀t∈anys, (∃i, i∈(uint64 | anys_in t i)) ⇒ any = primitive uint64_array_get
val anys_set : ∀t∈anys, (∃i, i∈(uint64 | anys_in t i)) ⇒ any ⇒ anys =
  primitive uint64_array_set
val anys_map : (any ⇒ any) ⇒ anys ⇒ anys = primitive uint64_array_map
val rec count : nat ⇒ uint64 ⇒ anys ⇒ nat = fun k i t {
  case k { Zero → 0 | S[k] → if anys_in t i { S[count k (i + 1u64) t] } else { 0 } }
}
val mix : anys = [| (3 : any), (5u64 : any), (true : any), (-1i32 : any) |]
val mix2 : anys = anys_map (fun x { x }) (anys_set mix 0u64 (7u8 : any))
val mix3 : anys = anys_set [| (1u64 : any), (2u64 : any), (3u64 : any) |] 1u64 (mix2 : any)
val _ : {} = println_nat (count 9 0u64 mix2 +ₙ count 9 0u64 mix3)

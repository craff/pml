// Sieve of Eratosthenes, in an array of booleans that changes in place.
include lib.bool
include lib.nat
include lib.uint64
include lib.array
include lib.array_region

type table = array⟨uint64,bool⟩

// The unary integers are only for the termination: they are not computed.
// The next [d] multiples of [p].
val rec cross : ∀n∈nat, ∀d∈uint64, n ≡ to_nat d ⇒ uint64 ⇒ uint64 ⇒ table ⇒ table =
  fun n d h p i t {
    if d =? 0u64 { t } else {
      use dec64 d {}; let l = to_nat (d - 1u64);
      case n {
        Zero → ✂
        S[n] → if inside t i { cross n (d - 1u64) {} p (i + p) (array_update t i false) }
               else { t }
      }
    }
  }
val multiples : uint64 ⇒ uint64 ⇒ uint64 ⇒ table ⇒ table = fun d p i t {
  cross (to_nat d) d {} p i t }
val rec sieve : ∀n∈nat, ∀d∈uint64, n ≡ to_nat d ⇒ uint64 ⇒ uint64 ⇒ table ⇒ table =
  fun n d h max p t {
    if d =? 0u64 { t } else {
      use dec64 d {}; let l = to_nat (d - 1u64);
      case n {
        Zero → ✂
        S[n] → if inside t p {
                 if array_get t p { sieve n (d - 1u64) {} max (p + 1u64) (multiples max p (p * p) t) }
                 else { sieve n (d - 1u64) {} max (p + 1u64) t }
               } else { t }
      }
    }
  }
val rec sum : ∀n∈nat, ∀d∈uint64, n ≡ to_nat d ⇒ table ⇒ uint64 ⇒ uint64 =
  fun n d h t acc {
    if d =? 0u64 { acc } else {
      use dec64 d {}; let l = to_nat (d - 1u64);
      case n {
        Zero → ✂
        S[n] → if inside t d {
                 sum n (d - 1u64) {} t
                   (if array_get t d { (acc * 31u64 + d) % 1099511627776u64 } else { acc })
               } else { acc }
      }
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
close sum sieve print_digits to_nat
val main : {} =
  let max = 30000000u64; let root = 5478u64;
  let t = sieve (to_nat root) root {} max 2u64 (array_make 0u64 max true);
  print_digits 64 (sum (to_nat max) max {} t 0u64); print "\n"

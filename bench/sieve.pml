// Sieve of Eratosthenes, in an array of booleans that changes in place.
include lib.bool
include lib.nat
include lib.uint64
include lib.array
include lib.uint64_rec

type table = array⟨uint64,bool⟩

// The next [d] multiples of [p].
val rec #loop cross : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ uint64 ⇒ table ⇒ table = fun d p i t {
  case d {
    0u64 → t
    d + 1u64 → if inside t i { cross d p (i + p) (array_update t i false) } else { t }
  }
}
val rec #loop sieve : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ uint64 ⇒ table ⇒ table = fun d max p t {
  case d {
    0u64 → t
    d + 1u64 →
      if inside t p {
        if array_get t p { sieve d max (p + 1u64) (cross (sized max) p (p * p) t) }
        else { sieve d max (p + 1u64) t }
      } else { t }
  }
}
val rec #loop sum : ∀o, sized64⟨o⟩ ⇒ table ⇒ uint64 ⇒ uint64 = fun d t acc {
  case d {
    0u64 → acc
    p + 1u64 →
      let i = p.int + 1u64;
      if inside t i {
        sum p t (if array_get t i { (acc * 31u64 + i) % 1099511627776u64 } else { acc })
      } else { acc }
  }
}
val rec print_digits : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ {} = fun k n {
  case k {
    0u64 → {}
    k + 1u64 → if n =? 0u64 { {} } else {
      print_digits k (n / 2u64);
      if n % 2u64 =? 0u64 { print "0" } else { print "1" } }
  }
}
close sum sieve cross print_digits sized to_nat
val main : {} =
  let max = 30000000u64; let root = 5478u64;
  let t = sieve (sized root) max 2u64 (array_make 0u64 max true);
  print_digits (sized 64u64) (sum (sized max) t 0u64); print "\n"

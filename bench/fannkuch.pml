// Fannkuch, as in the shootout, with a recursive function that gives all the permutations.
// For each of them, how many times can we reverse the first elements, as many as the first one
// says, before it is 0?
include lib.bool
include lib.nat
include lib.uint64
include lib.array
include lib.array_region

type perm = array⟨uint64,uint64⟩
val get : perm ⇒ uint64 ⇒ uint64 = fun t i { if inside t i { array_get t i } else { 0u64 } }
val put : perm ⇒ uint64 ⇒ uint64 ⇒ perm = fun t i x {
  if inside t i { array_update t i x } else { t } }

// The unary integers are only for the termination: they are not computed.
// Copy the elements before [d].
val rec copy : ∀n∈nat, ∀d∈uint64, n ≡ to_nat d ⇒ perm ⇒ perm ⇒ perm = fun n d h t u {
    if d =? 0u64 { u } else {
      use dec64 d {}; let l = to_nat (d - 1u64);
      case n {
        Zero → ✂
        S[n] → let i = d - 1u64; copy n i {} t (put u i (get t i))
      }
    }
  }
// Reverse the elements between [i] and [j], with [d] exchanges.
val rec reverse : ∀n∈nat, ∀d∈uint64, n ≡ to_nat d ⇒ uint64 ⇒ uint64 ⇒ perm ⇒ perm = fun n d h i j t {
    if d =? 0u64 { t } else {
      use dec64 d {}; let l = to_nat (d - 1u64);
      case n {
        Zero → ✂
        S[n] → let x = get t i; let y = get t j;
               reverse n (d - 1u64) {} (i + 1u64) (j - 1u64) (put (put t i y) j x)
      }
    }
  }
type flipped = { count : uint64 ; perm : perm }
// The number of steps is at most [n].
val rec flips : nat ⇒ uint64 ⇒ perm ⇒ flipped = fun n count t {
  case n {
    Zero → { count = count, perm = t }
    S[n] → let x = get t 0u64;
           if x =? 0u64 { { count = count, perm = t } } else {
             let d = (x + 1u64) / 2u64;
             flips n (count + 1u64) (reverse (to_nat d) d {} 0u64 x t) }
  }
}
// Move the first element after the [d] next ones.
val rec shift : ∀n∈nat, ∀d∈uint64, n ≡ to_nat d ⇒ uint64 ⇒ uint64 ⇒ perm ⇒ perm = fun n d h i x t {
    if d =? 0u64 { put t i x } else {
      use dec64 d {}; let l = to_nat (d - 1u64);
      case n {
        Zero → ✂
        S[n] → let j = i + 1u64; shift n (d - 1u64) {} j x (put t i (get t j))
      }
    }
  }

// There are always less than 2^6 steps. This is computed only once.
val steps : nat = 64
type state = { p : perm ; q : perm ; max : uint64 ; sum : uint64 ; even : bool }
val visit : uint64 ⇒ state ⇒ state = fun size s {
  let p = s.p;
  let f = flips steps 0u64 (copy (to_nat size) size {} p s.q);
  let n = f.count;
  { p = p, q = f.perm, max = if s.max < n { n } else { s.max },
    sum = if s.even { s.sum + n } else { s.sum - n }, even = not s.even }
}
val rec times : nat ⇒ (state ⇒ state) ⇒ state ⇒ state = fun n f s {
  case n { Zero → s | S[n] → times n f (f s) }
}
// All the permutations of the [d + 1] first elements.
val rec perms : nat ⇒ uint64 ⇒ uint64 ⇒ state ⇒ state = fun n d size s {
  case n {
    Zero → visit size s
    S[m] → times S[n] (fun s {
             let s = perms m (d - 1u64) size s;
             { p = shift (to_nat d) d {} 0u64 (get s.p 0u64) s.p, q = s.q, max = s.max,
               sum = s.sum, even = s.even } }) s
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
close copy reverse flips shift times perms print_digits to_nat
val main : {} =
  let id = fun i { i };
  let s = perms 9 9u64 10u64 { p = array_init 0u64 9u64 id, q = array_init 0u64 9u64 id,
                              max = 0u64, sum = 0u64, even = true };
  print_digits 64 s.max; print "\n"; print_digits 64 s.sum; print "\n"

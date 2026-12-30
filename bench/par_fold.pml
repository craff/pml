// The fold of a function on the integers from a to a + 2^k, with an associative
// operation. The two halves are computed in parallel down to a given depth. The
// function is the length of the Collatz sequence: nothing it allocates survives a GC.
include lib.bool
include lib.nat
include lib.uint64
include lib.uint64_rec

// Fold on 2^k integers.
val rec fold : ∀a, (a ⇒ a ⇒ a) ⇒ (uint64 ⇒ a) ⇒ nat ⇒ uint64 ⇒ uint64 ⇒ a =
  fun op f k size a {
    case k {
      Zero → f a
      S[k] → let half = size / 2u64;
             op (fold op f k half a) (fold op f k half (a + half))
    }
  }
val rec par_fold : ∀a, nat ⇒ (a ⇒ a ⇒ a) ⇒ (uint64 ⇒ a) ⇒ nat ⇒ uint64 ⇒ uint64 ⇒ a =
  fun d op f k size a {
    case d {
      Zero → fold op f k size a
      S[d] → case k {
        Zero → f a
        S[k] → let half = size / 2u64;
               let x = parallel { par_fold d op f k half a };
               let y = par_fold d op f k half (a + half);
               op (force x) y
      }
    }
  }

// The number of steps is bounded for termination.
val rec #loop collatz : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ uint64 ⇒ uint64 = fun n x acc {
  case n {
    0u64     → acc
    n + 1u64 → if x ≤ 1u64 { acc }
               else { if x % 2u64 =? 0u64 { collatz n (x / 2u64) (acc + 1u64) }
                      else { collatz n (3u64 * x + 1u64) (acc + 1u64) } }
  }
}
val length : uint64 ⇒ uint64 = fun x { collatz (sized 1000u64) x 0u64 }

val rec print_digits : nat ⇒ uint64 ⇒ {} = fun k n {
  case k {
    Zero → {}
    S[k] → if n =? 0u64 { {} } else {
      print_digits k (n / 2u64);
      if n % 2u64 =? 0u64 { print "0" } else { print "1" } }
  }
}
close sized fold par_fold length print_digits
val main : {} =
  print_digits 64 (par_fold 8 (fun x y { x + y }) length 22 4194304u64 1u64); print "\n"

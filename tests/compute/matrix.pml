// Matrices which change in place, with several tasks, and functions which read the old one.
include lib.uint64
include lib.uint64_order
include lib.uint64_rec
include lib.array
include lib.array_part
include lib.vector
include lib.matrix

// Add to each row the one with the number [k], and to each column its number.
val step : ∀n m∈uint64, upto⟨n⟩ ⇒ matrix⟨uint64,n,m⟩ ⇒ matrix⟨uint64,n,m⟩ = fun n m k t {
  let r = vector_init m (fun j { matrix_get n m t k j });
  matrix_change aligned_u64 3u64 n m (fun i {
    let d = i * 2u64; fun j x { x + d + vector_get m r j } }) t }
// The same function [down] has an integer or a matrix as accumulator.
val hash : ∀n m∈uint64, matrix⟨uint64,n,m⟩ ⇒ uint64 = fun n m t {
  use leq_refl64 n; use leq_refl64 m;
  down n (fun i acc {
    down m (fun j acc { (acc * 31u64 + matrix_get n m t i j) % 1000003u64 }) (sized m) {} acc
  }) (sized n) {} 0u64 }
val run : ∀n m∈uint64, shape⟨n,m⟩ ⇒ uint64 = fun n m h {
  use leq_refl64 n;
  let t : matrix⟨uint64,n,m⟩ = matrix_init n m {} (fun i j { i * 10u64 + j });
  hash n m (down n (step n m) (sized n) {} t) }
val say : bool ⇒ {} = fun b { if b { print "ok\n" } else { print "wrong\n" } }
val main : {} =
  say (run 0u64 0u64 {} =? 0u64);
  say (run 4u64 6u64 {} =? 72920u64);
  say (run 9u64 2u64 {} =? 803606u64)

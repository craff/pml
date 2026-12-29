// Shortest paths between all the nodes of a graph, with the algorithm of Floyd and Warshall.
// The matrix changes in place, with at most 32 tasks for each step.
include lib.bool
include lib.uint64
include lib.array
include lib.array_part
include lib.uint64_order
include lib.uint64_rec
include lib.vector
include lib.matrix

type square⟨n⟩ = matrix⟨uint64,n,n⟩

// Half of the edges are missing: their length is greater than all the paths.
val start : ∀n∈uint64, shape⟨n,n⟩ ⇒ square⟨n⟩ = fun n h { matrix_init n n {} (fun i j {
  if i =? j { 0u64 } else {
    let x = (i * i * 7919u64 + j * 7907u64 + i * j) % 200u64;
    if x < 100u64 { x + 1u64 } else { 1000000u64 } } }) }

// The paths that may use the node [k]: the row and the column of this node do not change.
val step : ∀n∈uint64, upto⟨n⟩ ⇒ square⟨n⟩ ⇒ square⟨n⟩ = fun n k t {
  let through = vector_init n (fun j { matrix_get n n t k j });
  let to = vector_init n (fun i { matrix_get n n t i k });
  matrix_change aligned_u64 5u64 n n (fun i {
    let d = vector_get n to i;
    fun j x { let y = d + vector_get n through j; if y < x { y } else { x } } }) t
}
val paths : ∀n∈uint64, square⟨n⟩ ⇒ square⟨n⟩ = fun n t {
  use leq_refl64 n; down n (step n) (sized n) {} t }
val hash : ∀n∈uint64, square⟨n⟩ ⇒ uint64 = fun n t {
  use leq_refl64 n;
  down n (fun i acc {
    down n (fun j acc { (acc * 31u64 + matrix_get n n t i j) % 1099511627776u64 }) (sized n) {} acc
  }) (sized n) {} 0u64 }
val rec print_digits : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ {} = fun k n {
  case k {
    0u64 → {}
    k + 1u64 → if n =? 0u64 { {} } else {
      print_digits k (n / 2u64);
      if n % 2u64 =? 0u64 { print "0" } else { print "1" } }
  }
}
close start paths hash print_digits sized
val main : {} = print_digits (sized 64u64) (hash 799u64 (paths 799u64 (start 799u64 {}))); print "\n"

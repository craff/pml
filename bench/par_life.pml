// The game of life on a square, where the cells outside are dead. There are two boards: each
// step writes the next generation in the old one, with at most 32 tasks.
include lib.bool
include lib.uint64
include lib.uint64_order
include lib.array
include lib.array_part
include lib.uint64_rec
include lib.vector
include lib.matrix

type board⟨n⟩ = matrix⟨uint64,n,n⟩
type state⟨n⟩ = { now : board⟨n⟩ ; old : board⟨n⟩ }

// The number of living cells among three of a row.
val three : ∀n∈uint64, board⟨n⟩ ⇒ upto⟨n⟩ ⇒ upto⟨n⟩ ⇒ uint64 = fun n t i j {
  let b = matrix_get n n t i j;
  let a = if j =? 0u64 { 0u64 } else { use pred_leq j n {} {}; matrix_get n n t i (j - 1u64) };
  let k = j + 1u64;
  let c = if k ≤ n { matrix_get n n t i k } else { 0u64 };
  a + b + c }
val cell : ∀n∈uint64, board⟨n⟩ ⇒ upto⟨n⟩ ⇒ upto⟨n⟩ ⇒ uint64 = fun n t i j {
  let x = matrix_get n n t i j;
  let b = three n t i j;
  let a = if i =? 0u64 { 0u64 } else { use pred_leq i n {} {}; three n t (i - 1u64) j };
  let k = i + 1u64;
  let c = if k ≤ n { three n t k j } else { 0u64 };
  let s = a + b + c;
  // the cell is counted
  if s =? 3u64 { 1u64 } else { if s =? 4u64 { x } else { 0u64 } } }
val next : ∀n∈uint64, state⟨n⟩ ⇒ state⟨n⟩ = fun n s {
  let t = s.now;
  let u = matrix_change aligned_u64 5u64 n n (fun i j x { cell n t i j }) s.old;
  { now = u, old = t } }
val rec #loop generations : ∀o, ∀n∈uint64, sized64⟨o⟩ ⇒ state⟨n⟩ ⇒ state⟨n⟩ = fun n k s {
  case k { 0u64 → s | k + 1u64 → generations n k (next n s) } }

val start : ∀n∈uint64, shape⟨n,n⟩ ⇒ state⟨n⟩ = fun n h {
  { now = matrix_init n n {} (fun i j {
      if ((i * i * 7u64 + j * j * 3u64 + i * j) % 11u64) ≤ 3u64 { 1u64 } else { 0u64 } })
  , old = matrix_init n n {} (fun i j { 0u64 }) } }
val hash : ∀n∈uint64, board⟨n⟩ ⇒ uint64 = fun n t {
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
close start next generations hash print_digits sized
val main : {} = print_digits (sized 64u64) (hash 1023u64 (generations 1023u64 (sized 100u64) (start 1023u64 {})).now); print "\n"

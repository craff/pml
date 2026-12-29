// ERROR: no update
include lib.uint64
include lib.array
include lib.array_part
include lib.vector
include lib.matrix
type square = matrix⟨uint64,3u64,3u64⟩
val sum : square ⇒ square = fun t {
  matrix_change aligned_u64 5u64 3u64 3u64 (fun i j x { x + matrix_get 3u64 3u64 t j i }) t }
val main : {} = let t = sum (matrix_init 3u64 3u64 {} (fun i j { i + j }));
  if matrix_get 3u64 3u64 t 1u64 2u64 =? 0u64 { print "0\n" } else { print "+\n" }

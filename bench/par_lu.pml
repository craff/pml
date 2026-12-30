// LU decomposition of a square matrix, in place, from a program of Sandmark
// (https://github.com/ocaml-bench/sandmark). There are at most 32 tasks for each step. The
// result is the one of the sequential program: see examples/lu.pml.
include lib.bool
include lib.uint64
include lib.array
include lib.uint64_order
include lib.uint64_rec
include lib.array_part
include lib.vector
include lib.matrix
include examples.lu
include lib.float64
include lib.float_string
include lib.string_print

val last : uint64 = 1199u64
type numbers = square⟨float64,last⟩

val start : shape⟨last,last⟩ ⇒ numbers = fun h { matrix_init last last {} (fun i j {
  let x = f64_of_u64 ((i * i * 7919u64 + j * 7907u64 + i * j) % 1000u64) /ᶠ 10f64 +ᶠ 1f64;
  if i =? j { x +ᶠ 1000f64 } else { x } }) }

val total : numbers ⇒ float64 = fun t {
  use leq_refl64 last;
  down last (fun i s {
    down last (fun j s { s +ᶠ matrix_get last last t i j }) (sized last) {} s
  }) (sized last) {} 0f64 }
close start lu total sized
val main : {} = print_str (f64_to_hexa (total (lu 5u64 last (start {})))); print "\n"

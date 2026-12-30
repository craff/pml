// LU decomposition of a square matrix, in place, from a program of Sandmark
// (https://github.com/ocaml-bench/sandmark). There are at most 32 tasks for each step.
include lib.bool
include lib.uint64
include lib.array
include lib.uint64_order
include lib.uint64_rec
include lib.array_part
include lib.vector
include lib.matrix
include lib.float64
include lib.float_string
include lib.string_print

val last : uint64 = 1199u64
type square = matrix⟨float64,last,last⟩

val start : shape⟨last,last⟩ ⇒ square = fun h { matrix_init last last {} (fun i j {
  let x = f64_of_u64 ((i * i * 7919u64 + j * 7907u64 + i * j) % 1000u64) /ᶠ 10f64 +ᶠ 1f64;
  if i =? j { x +ᶠ 1000f64 } else { x } }) }

// Remove the unknown [k] from the next rows: the factor of a row is kept in the column [k].
val step : upto⟨last⟩ ⇒ square ⇒ square = fun k t {
  let row = vector_init last (fun j { matrix_get last last t k j });
  let factors = vector_init last (fun i { matrix_get last last t i k /ᶠ vector_get last row k });
  matrix_change_after aligned_f64 5u64 last last k k (fun i {
    let f = vector_get last factors i;
    fun j x { if j =? k { f } else { x -ᶠ f *ᶠ vector_get last row j } } }) t
}
val decompose : square ⇒ square = fun t {
  use leq_refl64 last;
  down last (fun i t { let k = last - i; if k ≤ last { step k t } else { t } }) (sized last) {} t }
val total : square ⇒ float64 = fun t {
  use leq_refl64 last;
  down last (fun i s {
    down last (fun j s { s +ᶠ matrix_get last last t i j }) (sized last) {} s
  }) (sized last) {} 0f64 }
close start decompose total sized
val main : {} = print_str (f64_to_hexa (total (decompose (start {})))); print "\n"

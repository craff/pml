// Square root of the greatest eigenvalue of tA × A, for A(i,j) = 1 / ((i+j)(i+j+1)/2 + i+1), from a
// program of the Computer Language Benchmarks Game which is in Sandmark
// (https://github.com/ocaml-bench/sandmark). There is a task for 50 elements of a product.
// The error of these products is known: see lib/matrix_vector.pml.
include lib.nat
include lib.bool
include lib.uint64
include lib.array
include lib.uint64_order
include lib.uint64_rec
include lib.vector
include lib.float64
include lib.float64_products
include lib.matrix_vector
include lib.float_string
include lib.string_print

val last : uint64 = 1999u64
type vec = vector⟨float64,last⟩

val a : uint64 ⇒ uint64 ⇒ float64 = fun i j {
  1f64 /ᶠ f64_of_u64 ((i + j) * (i + j + 1u64) / 2u64 + i + 1u64) }
val a_t : uint64 ⇒ uint64 ⇒ float64 = fun i j { a j i }
val mult : vec ⇒ vec = fun u { matrix_vector last 50u64 a u }
val mult_t : vec ⇒ vec = fun u { matrix_vector last 50u64 a_t u }
val rec steps : nat ⇒ vec ⇒ vec ⇒ { u : vec ; v : vec } = fun n u v {
  case n {
    Zero → { u = u, v = v }
    S[n] → let v = mult_t (mult u); steps n (mult_t (mult v)) v
  }
}
close last steps sized
val main : {} =
  let one = vector_init last (fun i { 1f64 });
  let r = steps 10 one one;
  let u = vector_get last r.u; let v = vector_get last r.v;
  let vbv = f64_dot last u v; let vv = f64_dot last v v;
  print_str (f64_to_hexa (f64_sqrt (vbv /ᶠ vv))); print "\n"

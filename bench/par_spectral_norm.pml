// Square root of the greatest eigenvalue of tA × A, for A(i,j) = 1 / ((i+j)(i+j+1)/2 + i+1), from a
// program of the Computer Language Benchmarks Game which is in Sandmark
// (https://github.com/ocaml-bench/sandmark). There is a task for 50 elements of a product.
include lib.nat
include lib.bool
include lib.uint64
include lib.array
include lib.uint64_order
include lib.uint64_rec
include lib.vector
include lib.float64
include lib.float_string
include lib.string_print

val last : uint64 = 1999u64
type vec = vector⟨float64,last⟩

val a : uint64 ⇒ uint64 ⇒ float64 = fun i j {
  1f64 /ᶠ f64_of_u64 ((i + j) * (i + j + 1u64) / 2u64 + i + 1u64) }
val total : (upto⟨last⟩ ⇒ float64) ⇒ float64 = fun f {
  down last (fun i s { s +ᶠ f i }) (sized last) {} 0f64 }
val mult : vec ⇒ vec = fun u {
  par_init last 50u64 (fun i { total (fun j { a i j *ᶠ vector_get last u j }) }) }
val mult_t : vec ⇒ vec = fun u {
  par_init last 50u64 (fun i { total (fun j { a j i *ᶠ vector_get last u j }) }) }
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
  let vbv = total (fun i { vector_get last r.u i *ᶠ vector_get last r.v i });
  let vv  = total (fun i { vector_get last r.v i *ᶠ vector_get last r.v i });
  print_str (f64_to_hexa (f64_sqrt (vbv /ᶠ vv))); print "\n"

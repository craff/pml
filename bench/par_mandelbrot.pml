// Number of points in the Mandelbrot set, from a program of the Computer Language Benchmarks Game
// which is in Sandmark (https://github.com/ocaml-bench/sandmark). There is a task for 10 rows.
include lib.bool
include lib.uint64
include lib.array
include lib.uint64_order
include lib.uint64_rec
include lib.vector
include lib.list
include lib.float64
include lib.float_string
include lib.string_print

val last : uint64 = 1999u64

// One if the point stays in the set for all the steps.
val rec #loop escape : ∀o, sized64⟨o⟩ ⇒ float64 ⇒ float64 ⇒ float64 ⇒ float64 ⇒ float64 ⇒ uint64 =
  fun n cr ci zr zi t {
    case n {
      0u64 → 1u64
      p + 1u64 →
        let zi = 2f64 *ᶠ zr *ᶠ zi +ᶠ ci;
        let zr = t +ᶠ cr;
        let tr = zr *ᶠ zr; let ti = zi *ᶠ zi;
        if tr +ᶠ ti ≤ᶠ 4f64 { escape p cr ci zr zi (tr -ᶠ ti) } else { 0u64 }
    }
  }
val row : uint64 ⇒ uint64 = fun y {
  let half = f64_of_u64 (last + 1u64) /ᶠ 2f64;
  let ci = f64_of_u64 y /ᶠ half -ᶠ 1f64;
  use leq_refl64 last;
  down last (fun x acc {
    acc + escape (sized 50u64) (f64_of_u64 x /ᶠ half -ᶠ 1.5f64) ci 0f64 0f64 0f64 }) (sized last) {} 0u64
}
val print_digits : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ {} = fun k n {
  print_str (of_chars (decimal_from k n [])) }
val total : vector⟨uint64,last⟩ ⇒ uint64 = fun t {
  use leq_refl64 last; down last (fun i acc { acc + vector_get last t i }) (sized last) {} 0u64 }
close last escape row total print_digits sized
val main : {} =
  print_digits (sized 20u64) (total (par_init last 10u64 row));
  print "\n"

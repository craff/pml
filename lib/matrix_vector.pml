// Product of a matrix and a vector of [float64], with several tasks. The matrix is a
// function. The result is the same as without tasks, and the error of each element is known.
include lib.bool
include lib.nat
include lib.uint64
include lib.uint64_order
include lib.uint64_proofs
include lib.uint64_rec
include lib.array
include lib.vector
include lib.vector_par
include lib.matrix_laws
include lib.float64
include lib.float64_parts
include lib.float64_exact
include lib.float64_sums
include lib.float64_products

//// Product of a matrix and a vector ////////////////////////////////////////

type vec64⟨n⟩ = vector⟨float64,n⟩
type function_matrix⟨n⟩ = upto⟨n⟩ ⇒ upto⟨n⟩ ⇒ float64
// The row [i], and the elements of a vector.
val matrix_row : ∀n∈uint64, function_matrix⟨n⟩ ⇒ upto⟨n⟩ ⇒ family64⟨n⟩ = fun n a i { fun j { a i j } }
val entries64 : ∀n∈uint64, vec64⟨n⟩ ⇒ family64⟨n⟩ = fun n u { fun j { vector_get n u j } }
val row_product : ∀n∈uint64, function_matrix⟨n⟩ ⇒ vec64⟨n⟩ ⇒ upto⟨n⟩ ⇒ float64 = fun n a u i {
  f64_dot n (matrix_row n a i) (entries64 n u) }
val matrix_vector : nat ⇒ ∀n∈uint64, function_matrix⟨n⟩ ⇒ vec64⟨n⟩ ⇒ vec64⟨n⟩ = fun tasks n a u {
  par_init tasks n (row_product n a u) }

// Each element is a dot product, whose error is known. In particular, the number of tasks does not
// change the result.
val matrix_vector_error : ∀tasks∈nat, ∀n∈uint64, ∀a∈function_matrix⟨n⟩, ∀u∈vec64⟨n⟩, ∀i∈upto⟨n⟩,
    f64_finite (vector_get n (matrix_vector tasks n a u) i) ⇒
    dot_error⟨dot_sums n (matrix_row n a i) (entries64 n u),f64_value (vector_get n (matrix_vector tasks n a u) i)⟩ =
  fun tasks n a u i h {
    let r = row_product n a u; let v = par_init tasks n r; use vector_init_law n r i; f64_dot_error n (matrix_row n a i) (entries64 n u) {} }

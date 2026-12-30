// Product of a matrix and a vector of [float64], with a task for each block of rows. The matrix is a
// function. The result is the same as without tasks, and the error of each element is known.
include lib.bool
include lib.nat
include lib.uint64
include lib.uint64_order
include lib.uint64_proofs
include lib.uint64_rec
include lib.array
include lib.vector
include lib.float64
include lib.float64_parts
include lib.float64_exact
include lib.float64_sums
include lib.float64_products

//// Parallel initialisation /////////////////////////////////////////////////

val vector_init_law : ∀a, ∀n∈uint64, ∀f∈(upto⟨n⟩ ⇒ a), ∀i∈upto⟨n⟩, vector_get n (vector_init n f) i ≡ f i =
  fun n f i { use zero_leq64 i; use zero_leq64 n; use inside_init 0u64 n f i; get_init 0u64 n f i }
val vector_ext : ∀a, ∀n∈uint64, ∀t u∈vector⟨a,n⟩, (∀i∈upto⟨n⟩, vector_get n t i ≡ vector_get n u i) ⇒ t ≡ u =
  fun n t u h {
    let same : (∀q∈index⟨uint64,t⟩, array_get t q ≡ array_get u q) = fun q { use inside_law t q; h q };
    array_ext t u {} {} same }

val block_law : ∀a, ∀n∈uint64, ∀f∈(upto⟨n⟩ ⇒ a), ∀lo hi∈uint64, ∀h∈(hi ≤ n), ∀i∈upto⟨n⟩,
    inside (block_init n f lo hi h) i ⇒ array_get (block_init n f lo hi h) i ≡ f i = fun n f lo hi h i c {
  let g = block_function n f lo hi {}; use inside_init lo hi g i;
  if lo ≤ i && i ≤ hi { use get_init lo hi g i; qed } else { ✂ } }

val par_block_law : ∀a, ∀n∈uint64, ∀size∈pos64, ∀f∈(upto⟨n⟩ ⇒ a), ∀c∈uint64, ∀i∈upto⟨n⟩,
    inside (force (par_block n size f c)) i ⇒ array_get (force (par_block n size f c)) i ≡ f i =
  fun n size f c i h {
    let lo = c * size; let hi = lo + (size - 1u64); use leq_refl64 n;
    if hi ≤ n { let t = block_init n f lo hi {}; block_law n f lo hi {} i {} }
    else { let t = block_init n f lo n {}; block_law n f lo n {} i {} }
  }
val par_init_law : ∀a, ∀n∈uint64, ∀size∈pos64, ∀f∈(upto⟨n⟩ ⇒ a), ∀i∈upto⟨n⟩,
    vector_get n (par_init n size f) i ≡ f i = fun n size f i {
  let m = n / size; let b = par_block n size f; let tasks = vector_init m b; let g = par_element n m size f tasks;
  use vector_init_law n g i; let c = i / size;
  if c ≤ m {
    use vector_init_law m b c; let t = force (par_block n size f c);
    if inside t i { use par_block_law n size f c i {}; qed } else { qed }
  } else { qed }
}
// The tasks do not change the result.
val par_init_same : ∀a, ∀n∈uint64, ∀size∈pos64, ∀f∈(upto⟨n⟩ ⇒ a), par_init n size f ≡ vector_init n f =
  fun n size f {
    let t = par_init n size f; let u = vector_init n f;
    let same : (∀i∈upto⟨n⟩, vector_get n t i ≡ vector_get n u i) = fun i {
      use par_init_law n size f i; use vector_init_law n f i; qed };
    vector_ext n t u same }

//// Product of a matrix and a vector ////////////////////////////////////////

type vec64⟨n⟩ = vector⟨float64,n⟩
type function_matrix⟨n⟩ = upto⟨n⟩ ⇒ upto⟨n⟩ ⇒ float64
// The row [i], and the elements of a vector.
val matrix_row : ∀n∈uint64, function_matrix⟨n⟩ ⇒ upto⟨n⟩ ⇒ family64⟨n⟩ = fun n a i { fun j { a i j } }
val entries64 : ∀n∈uint64, vec64⟨n⟩ ⇒ family64⟨n⟩ = fun n u { fun j { vector_get n u j } }
val row_product : ∀n∈uint64, function_matrix⟨n⟩ ⇒ vec64⟨n⟩ ⇒ upto⟨n⟩ ⇒ float64 = fun n a u i {
  f64_dot n (matrix_row n a i) (entries64 n u) }
val matrix_vector : ∀n∈uint64, pos64 ⇒ function_matrix⟨n⟩ ⇒ vec64⟨n⟩ ⇒ vec64⟨n⟩ = fun n size a u {
  par_init n size (row_product n a u) }

// Each element is a dot product, whose error is known. In particular, the size of the tasks does not
// change the result.
val matrix_vector_error : ∀n∈uint64, ∀size∈pos64, ∀a∈function_matrix⟨n⟩, ∀u∈vec64⟨n⟩, ∀i∈upto⟨n⟩,
    f64_finite (vector_get n (matrix_vector n size a u) i) ⇒
    dot_error⟨S[to_nat n],f64_value (vector_get n (matrix_vector n size a u) i),
              exact_dot n (matrix_row n a i) (entries64 n u),absolute_dot n (matrix_row n a i) (entries64 n u)⟩ =
  fun n size a u i h {
    let r = row_product n a u; use par_init_law n size r i; f64_dot_error n (matrix_row n a i) (entries64 n u) {} }

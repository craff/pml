// LU decomposition of a square matrix, in place and without pivot, from a program of Sandmark
// (https://github.com/ocaml-bench/sandmark), and the proof that the parallel program gives the same
// numbers as the sequential one, to the last bit. No axiom about the operations is needed.
include lib.bool
include lib.uint64
include lib.array
include lib.uint64_order
include lib.uint64_rec
include lib.array_part
include lib.vector
include lib.matrix
include lib.float64
include lib.matrix_laws

type square⟨a,n⟩ = matrix⟨a,n,n⟩

// Remove the unknown [k] from the next rows, with at most 2^d tasks: the factor of a row is kept in
// the column [k].
val lu_step : uint64 ⇒ ∀n∈uint64, upto⟨n⟩ ⇒ square⟨float64,n⟩ ⇒ square⟨float64,n⟩ = fun d n k t {
  let row = vector_init n (fun j { matrix_get n n t k j });
  let factors = vector_init n (fun i { matrix_get n n t i k /ᶠ vector_get n row k });
  matrix_change_after aligned_f64 d n n k k (fun i {
    let f = vector_get n factors i;
    fun j x { if j =? k { f } else { x -ᶠ f *ᶠ vector_get n row j } } }) t
}
val lu : uint64 ⇒ ∀n∈uint64, square⟨float64,n⟩ ⇒ square⟨float64,n⟩ = fun d n t {
  use leq_refl64 n;
  down n (fun i t { let k = n - i; if k ≤ n { lu_step d n k t } else { t } }) (sized n) {} t }

type cell_change⟨n⟩ = upto⟨n⟩ ⇒ upto⟨n⟩ ⇒ float64 ⇒ float64
val after_tasks : ∀d e n∈uint64, ∀k∈upto⟨n⟩, ∀f∈cell_change⟨n⟩, ∀t∈square⟨float64,n⟩,
    matrix_change_after aligned_f64 d n n k k f t ≡ matrix_change_after aligned_f64 e n n k k f t =
  fun d e n k f t { matrix_after_tasks aligned_f64 d e n n k k f t }
val after_cells : ∀d n∈uint64, ∀k∈upto⟨n⟩, ∀f∈cell_change⟨n⟩, ∀t∈square⟨float64,n⟩, ∀i j∈upto⟨n⟩,
    matrix_get n n (matrix_change_after aligned_f64 d n n k k f t) i j
      ≡ (if k < i { if k ≤ j { f i j (matrix_get n n t i j) } else { matrix_get n n t i j } }
         else { matrix_get n n t i j }) = fun d n k f t i j { matrix_after_get aligned_f64 d n n k k f t i j }
val lu_step_tasks : ∀d e n∈uint64, ∀k∈upto⟨n⟩, ∀t∈square⟨float64,n⟩, lu_step d n k t ≡ lu_step e n k t =
  fun d e n k t {
    let row = vector_init n (fun j { matrix_get n n t k j });
    let factors = vector_init n (fun i { matrix_get n n t i k /ᶠ vector_get n row k });
    let f : upto⟨n⟩ ⇒ upto⟨n⟩ ⇒ float64 ⇒ float64 = fun i {
      let f = vector_get n factors i;
      fun j x { if j =? k { f } else { x -ᶠ f *ᶠ vector_get n row j } } };
    let u = matrix_change_after aligned_f64 d n n k k f t; let v = matrix_change_after aligned_f64 e n n k k f t;
    show u ≡ v using after_tasks d e n k f t;
    show lu_step d n k t ≡ u; show lu_step e n k t ≡ v; qed
  }

// What a step computes: the cell (i,j) after the step [k], from the cells before it.
type cells⟨n⟩ = upto⟨n⟩ ⇒ upto⟨n⟩ ⇒ float64
val get_cell : ∀n∈uint64, square⟨float64,n⟩ ⇒ cells⟨n⟩ = fun n t i j { matrix_get n n t i j }
val after_step : ∀n∈uint64, upto⟨n⟩ ⇒ cells⟨n⟩ ⇒ upto⟨n⟩ ⇒ upto⟨n⟩ ⇒ float64 = fun n k c i j {
  if k < i {
    if j =? k { c i k /ᶠ c k k } else {
      if k ≤ j { c i j -ᶠ (c i k /ᶠ c k k) *ᶠ c k j } else { c i j } }
  } else { c i j } }

val lu_step_cells : ∀d n∈uint64, ∀k∈upto⟨n⟩, ∀t∈square⟨float64,n⟩, ∀i j∈upto⟨n⟩,
    get_cell n (lu_step d n k t) i j ≡ after_step n k (get_cell n t) i j = fun d n k t i j {
  let row = vector_init n (fun j { matrix_get n n t k j });
  let factors = vector_init n (fun i { matrix_get n n t i k /ᶠ vector_get n row k });
  let f : cell_change⟨n⟩ = fun i {
    let f = vector_get n factors i;
    fun j x { if j =? k { f } else { x -ᶠ f *ᶠ vector_get n row j } } };
  let u = matrix_change_after aligned_f64 d n n k k f t; show lu_step d n k t ≡ u;
  after_cells d n k f t i j; let x = matrix_get n n t i j;
  vector_init_law n (fun j { matrix_get n n t k j }) j; vector_init_law n (fun j { matrix_get n n t k j }) k;
  vector_init_law n (fun i { matrix_get n n t i k /ᶠ vector_get n row k }) i;
  let rj = matrix_get n n t k j; let rk = matrix_get n n t k k; let ck = matrix_get n n t i k; let q = ck /ᶠ rk;
  show vector_get n row j ≡ rj; show vector_get n row k ≡ rk; show vector_get n factors i ≡ q;
  use leq_refl64 k;
  if j =? k { use equal64 j k {}; qed } else { qed }
}

// The composition of functions which are equal.
val rec down_same : ∀a, ∀n∈uint64, ∀f g∈(upto⟨n⟩ ⇒ a ⇒ a), (∀i∈upto⟨n⟩, ∀x∈a, f i x ≡ g i x) ⇒
    ∀o, ∀k∈sized64⟨o⟩, ∀h∈(k.int ≤ n), ∀x∈a, down n f k h x ≡ down n g k h x = fun n f g e k h x {
  let i = k.int; use e i x; let y = f i x;
  case k {
    0u64     → qed
    p + 1u64 → use pred_leq i n {} {}; use down_same n f g e p {} y; qed
  }
}

// The number of tasks does not change the result: d = 0 is the sequential program.
val lu_tasks : ∀d e n∈uint64, ∀t∈square⟨float64,n⟩, lu d n t ≡ lu e n t = fun d e n t {
  use leq_refl64 n;
  let f : upto⟨n⟩ ⇒ square⟨float64,n⟩ ⇒ square⟨float64,n⟩ =
    fun i t { let k = n - i; if k ≤ n { lu_step d n k t } else { t } };
  let g : upto⟨n⟩ ⇒ square⟨float64,n⟩ ⇒ square⟨float64,n⟩ =
    fun i t { let k = n - i; if k ≤ n { lu_step e n k t } else { t } };
  let same : (∀i∈upto⟨n⟩, ∀x∈square⟨float64,n⟩, f i x ≡ g i x) = fun i x {
    let k = n - i; if k ≤ n { lu_step_tasks d e n k x } else { qed } };
  down_same n f g same (sized n) {} t
}

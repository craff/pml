// What the program of examples/lu.pml computes: each number of the result is given by the numbers of the
// initial matrix and by the ones of the result that are before it. No axiom about the operations is
// needed.
include lib.bool
include lib.nat
include lib.nat_proofs
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.array
include lib.vector
include lib.matrix
include lib.float64
include lib.matrix_laws
include examples.lu

// a i j - c i 0 * c 0 j - ... - c i (p-1) * c (p-1) j, in this order.
val rec reduced : ∀n∈uint64, cells⟨n⟩ ⇒ cells⟨n⟩ ⇒ upto⟨n⟩ ⇒ upto⟨n⟩ ⇒ ∀o, ∀p∈sized64⟨o⟩, p.int ≤ n ⇒ float64 =
  fun n a c i j p h {
    case p {
      0u64     → a i j
      q + 1u64 → use pred_leq p.int n {} {}; let k = q.int; reduced n a c i j q {} -ᶠ c i k *ᶠ c k j
    }
  }
// It only uses the cells before the row and the column [p].
type same_cell⟨n,c,e,i,j⟩ = (c i j ≡ e i j)
val rec reduced_same : ∀n∈uint64, ∀a c e∈cells⟨n⟩, ∀i j∈upto⟨n⟩, ∀o, ∀p∈sized64⟨o⟩, ∀h∈(p.int ≤ n),
    (∀k∈upto⟨n⟩, k < p.int ⇒ c i k ≡ e i k) ⇒ (∀k∈upto⟨n⟩, k < p.int ⇒ c k j ≡ e k j) ⇒
    reduced n a c i j p h ≡ reduced n a e i j p h = fun n a c e i j p h f g {
  let m = p.int;
  case p {
    0u64     → qed
    q + 1u64 →
      use pred_leq m n {} {}; let k = q.int; use previous_index 0u64 m {} (zero_leq64 (0u64 + m));
      use add_comm 0u64 m; use add_zero m; use add_comm 0u64 k; use add_zero k; show k < m;
      f k {}; g k {}; use lt_leq k m {};
      let f2 : (∀l∈upto⟨n⟩, l < k ⇒ c i l ≡ e i l) = fun l hl { use lt_leq_trans64 l k m {} {}; f l {} };
      let g2 : (∀l∈upto⟨n⟩, l < k ⇒ c l j ≡ e l j) = fun l hl { use lt_leq_trans64 l k m {} {}; g l {} };
      use reduced_same n a c e i j q {} f2 g2;
      qed
  }
}
val reduced_next : ∀n∈uint64, ∀a c∈cells⟨n⟩, ∀i j k∈upto⟨n⟩, ∀h1∈(k ≤ n), ∀h2∈(k + 1u64 ≤ n), k < k + 1u64 ⇒
    reduced n a c i j (sized (k + 1u64)) h2 ≡ reduced n a c i j (sized k) h1 -ᶠ c i k *ᶠ c k j =
  fun n a c i j k h1 h2 h {
    let l = k + 1u64; use add_sub k 1u64; use lt_pos k l {}; let zero = 0u64; use leq_refl64 zero;
    if l =? 0u64 { use eq_equal l zero {}; lt_absurd64 zero zero {} {} } else { use dec64 l {}; qed } }

val lt_trans64b : ∀x y z∈uint64, x < y ⇒ y < z ⇒ x < z = fun x y z h1 h2 {
  use lt_leq y z {}; lt_leq_trans64 x y z {} {} }

//// The invariant of the loop ///////////////////////////////////////////////

// The cell (i,j) before the step [m], from the initial matrix [a] and the current one [c].
val formula : ∀n∈uint64, cells⟨n⟩ ⇒ cells⟨n⟩ ⇒ upto⟨n⟩ ⇒ upto⟨n⟩ ⇒ upto⟨n⟩ ⇒ float64 = fun n a c m i j {
  if j < i {
    if j < m { reduced n a c i j (sized j) {} /ᶠ c j j } else { reduced n a c i j (sized m) {} }
  } else {
    if i ≤ m { reduced n a c i j (sized i) {} } else { reduced n a c i j (sized m) {} }
  }
}
type invariant⟨n,a,c,m⟩ = ∀i∈upto⟨n⟩, ∀j∈upto⟨n⟩, c i j ≡ formula n a c m i j

val same_step : ∀n∈uint64, ∀k∈upto⟨n⟩, ∀c∈cells⟨n⟩, ∀i j∈upto⟨n⟩, (i ≤ k || j < k) ⇒ after_step n k c i j ≡ c i j =
  fun n k c i j h {
    let x = c i j;
    if k < i {
      use lt_not_leq64 k i {}; use lt_not_leq64 j k {};
      if j =? k { use eq_equal j k {}; use leq_refl64 k; ✂ } else { qed }
    } else { qed }
  }

type next_cells⟨n,k,c,e⟩ = ∀i∈upto⟨n⟩, ∀j∈upto⟨n⟩, e i j ≡ after_step n k c i j

// The formula with the cells of the next step, when they are the same.
val move_reduced : ∀n∈uint64, ∀k∈upto⟨n⟩, ∀a c e∈cells⟨n⟩, next_cells⟨n,k,c,e⟩ ⇒ ∀i j∈upto⟨n⟩, ∀m∈upto⟨n⟩,
    m ≤ i ⇒ m ≤ j ⇒ m ≤ k ⇒ reduced n a e i j (sized m) {} ≡ reduced n a c i j (sized m) {} =
  fun n k a c e next i j m h1 h2 h3 {
    let f : (∀l∈upto⟨n⟩, l < m ⇒ e i l ≡ c i l) = fun l hl {
      use lt_leq_trans64 l m k {} {}; next i l; same_step n k c i l {} };
    let g : (∀l∈upto⟨n⟩, l < m ⇒ e l j ≡ c l j) = fun l hl {
      use lt_leq_trans64 l m k {} {}; use lt_leq l k {}; next l j; same_step n k c l j {} };
    reduced_same n a e c i j (sized m) {} f g
  }

val step_invariant : ∀n∈uint64, ∀k∈upto⟨n⟩, ∀a c e∈cells⟨n⟩, k < n ⇒ next_cells⟨n,k,c,e⟩ ⇒
    invariant⟨n,a,c,k⟩ ⇒ k + 1u64 ≤ n ⇒ invariant⟨n,a,e,k + 1u64⟩ = fun n k a c e hk next inv h1 i j {
  let l = k + 1u64; use next_index k n {}; use lt_leq k l {}; use leq_refl64 k; use leq_refl64 i; use leq_refl64 j;
  let y = e i j; let x = c i j; next i j; inv i j;
  if i ≤ k {
    same_step n k c i j {}; use leq_trans64 i k l {} {};
    if j < i {
      use lt_leq_trans64 j i k {} {}; use lt_leq j k {}; use lt_trans64b j k l {} {}; use lt_leq j i {};
      move_reduced n k a c e next i j j {} {} {}; next j j; same_step n k c j j {}; let z = c j j; qed
    } else {
      use not_lt_leq j i {}; move_reduced n k a c e next i j i {} {} {}; qed }
  } else {
    use not_leq_lt k i {}; use lt_leq k i {}; use next_index k i {};
    if j < k {
      use lt_trans64b j k l {} {}; use lt_leq_trans64 j k i {} {}; use lt_leq j k {}; use lt_leq j i {};
      same_step n k c i j {}; next j j; same_step n k c j j {}; let z = c j j;
      move_reduced n k a c e next i j j {} {} {}; qed
    } else {
      use not_lt_leq j k {};
      if j =? k {
        use eq_equal j k {}; next k k; same_step n k c k k {}; let z = c k k;
        move_reduced n k a c e next i k k {} {} {}; qed
      } else {
        use strict k j {} {}; use next_index k j {}; use eq_refl64 k;
        next i k; next k j; same_step n k c k j {}; let f = c i k /ᶠ c k k; show e i k ≡ f; let z = c k j;
        move_reduced n k a c e next i j k {} {} {}; reduced_next n a e i j k {} {} {};
        let r = reduced n a e i j (sized l) {};
        show y ≡ r;
        if j < l { lt_absurd64 j l {} {} } else {
          if j < i { qed } else {
            if i ≤ l { use leq_anti64 i l {} {}; show i ≡ l; qed } else { qed } } }
      }
    }
  }
}

//// The whole program ///////////////////////////////////////////////////////

val last_step : ∀d n∈uint64, ∀t∈square⟨float64,n⟩, n ≤ n ⇒ lu_step d n n t ≡ t = fun d n t h {
  let u = lu_step d n n t;
  let same : (∀i∈upto⟨n⟩, ∀j∈upto⟨n⟩, array_get u (cell_index n i j) ≡ array_get t (cell_index n i j)) = fun i j {
    lu_step_cells d n n t i j; same_step n n (get_cell n t) i j {}; get_law n n u i j; get_law n n t i j;
    let x = matrix_get n n t i j; let y = matrix_get n n u i j; qed };
  matrix_ext n n u t same
}

val remaining : ∀n x∈uint64, x ≤ n ⇒ n - x ≤ n = fun n x h {
  use zero_leq64 x; use sub_nat n x {}; use leq_nat (n - x) n; use minus_leq (to_nat n) (to_nat x); qed }

val sub_zero64 : ∀n∈uint64, n - 0u64 ≡ n = fun n { use add_zero n; use add_sub n 0u64; qed }

// The number of the step, when [x] steps remain after it.
type step_number⟨n,x⟩ = { next : (n - x) + 1u64 ≡ n - (x - 1u64) ; small : n - x < n ; last : n - (x - 1u64) ≤ n }
val find_step : ∀n x∈uint64, (x =? 0u64) ≡ false ⇒ x ≤ n ⇒ step_number⟨n,x⟩ = fun n x h1 h2 {
  let y = x - 1u64; let m = n - x; let z = n - y;
  use sub_add n x; use sub_add x 1u64; use add_comm y 1u64; use add_assoc m 1u64 y; use add_sub (m + 1u64) y;
  show m + 1u64 ≡ z;
  use to_nat_zero; use lt_nat 0u64 x; use eq_nat x 0u64; use dec64 x {}; use sub_lt n x {} {};
  use pred_leq x n {} {}; remaining n y {}; { next = {}, small = {}, last = {} } }
type step_function⟨n⟩ = upto⟨n⟩ ⇒ square⟨float64,n⟩ ⇒ square⟨float64,n⟩
type lu_steps⟨d,n,f⟩ = ∀x∈upto⟨n⟩, ∀t∈square⟨float64,n⟩, f x t ≡ lu_step d n (n - x) t
val rec lu_loop : ∀d n∈uint64, ∀a∈cells⟨n⟩, ∀f∈step_function⟨n⟩, lu_steps⟨d,n,f⟩ ⇒
    ∀o, ∀k∈sized64⟨o⟩, ∀h∈(k.int ≤ n), ∀t∈square⟨float64,n⟩, invariant⟨n,a,get_cell n t,n - k.int⟩ ⇒
    invariant⟨n,a,get_cell n (down n f k h t),n⟩ = fun d n a f hf k h t inv {
  let x = k.int; let m = n - x; remaining n x {}; hf x t; let u = f x t;
  case k {
    0u64     → use eq_equal x 0u64 {}; use sub_zero64 n; use leq_refl64 n; last_step d n t {}; inv
    p + 1u64 →
      use pred_leq x n {} {}; let s = find_step n x {} {}; use s.next; use s.small; use s.last;
      let c = get_cell n t; let e = get_cell n u;
      let next : next_cells⟨n,m,c,e⟩ = fun i j { lu_step_cells d n m t i j };
      lu_loop d n a f hf p {} u (step_invariant n m a c e {} next inv {})
  }
}

val first_invariant : ∀n∈uint64, ∀a∈cells⟨n⟩, 0u64 ≤ n ⇒ invariant⟨n,a,a,0u64⟩ = fun n a h i j {
  let z = 0u64; let x = a i j; use zero_leq64 j; use zero_leq64 i;
  if j < i { if j < z { lt_absurd64 j z {} {} } else { qed } } else {
    if i ≤ z { use leq_anti64 i z {} {}; show i ≡ z; qed } else { qed } } }

val lu_result : uint64 ⇒ ∀n∈uint64, square⟨float64,n⟩ ⇒ cells⟨n⟩ = fun d n t { get_cell n (lu d n t) }
// The number of the row [i] and of the column [j], computed from the initial matrix [a] and the result [c].
val lu_cell : ∀n∈uint64, cells⟨n⟩ ⇒ cells⟨n⟩ ⇒ upto⟨n⟩ ⇒ upto⟨n⟩ ⇒ float64 = fun n a c i j {
  if j < i { reduced n a c i j (sized j) {} /ᶠ c j j } else { reduced n a c i j (sized i) {} } }

// The numbers of the result c. For i ≤ j, this is the upper part:
//   c i j = a i j - c i 0 * c 0 j - ... - c i (i-1) * c (i-1) j
// and for j < i, the factors:
//   c i j = (a i j - c i 0 * c 0 j - ... - c i (j-1) * c (j-1) j) / c j j
val lu_cells : ∀d n∈uint64, ∀t∈square⟨float64,n⟩, ∀i j∈upto⟨n⟩,
    lu_result d n t i j ≡ lu_cell n (get_cell n t) (lu_result d n t) i j = fun d n t i j {
  use leq_refl64 n; use sub_self n; use zero_leq64 n; let a = get_cell n t;
  let f : step_function⟨n⟩ = fun i t { let k = n - i; if k ≤ n { lu_step d n k t } else { t } };
  let hf : lu_steps⟨d,n,f⟩ = fun x t { remaining n x {}; qed };
  let r = down n f (sized n) {} t; show lu d n t ≡ r;
  let inv = lu_loop d n a f hf (sized n) {} t (first_invariant n a {}); inv i j;
  let c = get_cell n r; show lu_result d n t ≡ c; let y = c i j; let z = c j j;
  if j < i { use lt_leq_trans64 j i n {} {}; qed } else { qed }
}

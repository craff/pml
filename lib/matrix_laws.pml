// The contents of a matrix after a parallel change: the new value of a cell only depends on its
// row, its column and its old value. So the result is the same for any number of tasks, for example
// without any parallelism, and for all the types of elements.
include lib.bool
include lib.nat
include lib.nat_proofs
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.array
include lib.array_part
include lib.vector
include lib.matrix

val same64 : ∀x∈uint64, x =? x = fun x { use eq_nat x x; use compare_refl (to_nat x); qed }
val nat_eq_compare : ∀m n∈nat, nat_eq m n ⇒ compare m n ≡ Eq =
  fun m n h { case compare m n { Ls → ✂ | Eq → qed | Gr → ✂ } }
val equal64 : ∀x y∈uint64, x =? y ⇒ x ≡ y = fun x y h {
  use eq_nat x y; use nat_eq_compare (to_nat x) (to_nat y) {};
  use compare_eq (to_nat x) (to_nat y) {}; use to_nat_inj x y {}; qed }
val lt_absurd64 : ∀a, ∀x y∈uint64, x < y ⇒ y ≤ x ⇒ a = fun x y h1 h2 { use lt_not_leq64 x y {}; ✂ }
val lt_different : ∀x y∈uint64, x < y ⇒ x ≡ y ⇒ ∀b, b = fun x y h e { use leq_refl64 x; lt_absurd64 x y {} {} }
val not_lt_leq : ∀x y∈uint64, (x < y) ≡ false ⇒ y ≤ x = fun x y h {
  if y ≤ x { qed } else { use not_leq_lt x y {}; ✂ } }
val strict : ∀x y∈uint64, x ≤ y ⇒ (y =? x) ≡ false ⇒ x < y = fun x y h e {
  if y ≤ x { use leq_anti64 x y {} {}; use same64 x; ✂ } else { not_leq_lt x y {} } }

//// Vectors //////////////////////////////////////////////////////////////////

val vector_init_law : ∀a, ∀n∈uint64, ∀f∈(upto⟨n⟩ ⇒ a), ∀i∈upto⟨n⟩, vector_get n (vector_init n f) i ≡ f i =
  fun n f i { use zero_leq64 i; use zero_leq64 n; use inside_init 0u64 n f i; get_init 0u64 n f i }
val vector_ext : ∀a, ∀n∈uint64, ∀t u∈vector⟨a,n⟩, (∀i∈upto⟨n⟩, vector_get n t i ≡ vector_get n u i) ⇒ t ≡ u =
  fun n t u h {
    let same : (∀q∈index⟨uint64,t⟩, array_get t q ≡ array_get u q) = fun q { use inside_law t q; h q };
    array_ext t u {} {} same }

//// A row ////////////////////////////////////////////////////////////////////

// The cell before p + (j + k).
type previous⟨p,j,k⟩ = { eq : (p + (j + (k - 1u64))) + 1u64 ≡ p + (j + k)
                       ; lt : p + (j + (k - 1u64)) < p + (j + k) }
val previous_cell : ∀p j k∈uint64, (k =? 0u64) ≡ false ⇒ j ≤ j + k ⇒ p ≤ p + (j + k) ⇒
    previous⟨p,j,k⟩ = fun p j k h1 h2 h3 {
  let l = k - 1u64; let i = j + l; let y = p + i; let x = p + (j + k);
  use sub_add k 1u64; use add_assoc j l 1u64; use add_assoc p i 1u64;
  show y + 1u64 ≡ x;
  // x is not 0
  use dec64 k {}; use add_nat j k {}; use add_nat p (j + k) {};
  use add_n_succ (to_nat j) (to_nat l); use add_n_succ (to_nat p) (to_nat j +ₙ to_nat l);
  use to_nat_zero; use lt_nat 0u64 x; use pos_leq_one x {}; use sub_lt x 1u64 {} {}; use add_sub y 1u64;
  { eq = {}, lt = {} }
}
// The first column.
val leq_first : ∀p j k∈uint64, j ≤ j + k ⇒ p ≤ p + (j + k) ⇒ p + j ≤ p + (j + k) = fun p j k h1 h2 {
  let a = to_nat j; let b = to_nat k; use add_nat j k {}; use add_nat p (j + k) {};
  use leq_add_l b a; use nat_add_comm a b; use leq_nat j (j + k); use add_no_carry p j (j + k) {} {};
  use leq_refl (to_nat p); use leq_add (to_nat p) a (to_nat p) (a +ₙ b) {} {};
  use leq_nat (p + j) (p + (j + k)); qed }

open change_row change_rows
// The index [q] is in the columns from [j0] to [j0 + k] of the row that starts at [p].
val in_columns : uint64 ⇒ uint64 ⇒ uint64 ⇒ uint64 ⇒ bool = fun p j0 k q {
  if p + j0 ≤ q { q ≤ p + (j0 + k) } else { false } }

val rec change_row_law : ∀a, ∀m∈uint64, ∀j0∈upto⟨m⟩, ∀f∈(upto⟨m⟩ ⇒ a ⇒ a), ∀lo hi∈uint64,
    ∀t∈between_part⟨a,lo,hi⟩, ∀p∈uint64, ∀h1∈(lo ≤ p), ∀h2∈in_row⟨p,m,hi⟩,
    ∀o, ∀k∈sized64⟨o⟩, ∀h∈(k.int ≤ m - j0), ∀q∈uint64, lo ≤ q ⇒ q ≤ hi ⇒
    array_get (change_row m j0 f lo hi t p h1 h2 k h) q
      ≡ (if in_columns p j0 k.int q { f (q - p) (array_get t q) } else { array_get t q }) =
  fun m j0 f lo hi t p h1 h2 k h q hq1 hq2 {
    let n = k.int; let j = j0 + n; let x0 = p + j; use shift_leq j0 m n {} {};
    use h2 j; use leq_trans64 lo p x0 {} {}; use inside_bounds lo hi t x0 {} {};
    use inside_bounds lo hi t q {} {};
    use get_part t x0; let x = f j (part_get t x0);
    use min_part t x0 x; use max_part t x0 x; use inside_part t x0 x q;
    let t' = part_update t x0 x;
    use add_comm p j; use add_sub j p; use leq_refl64 x0;
    case k {
      0u64     →
        use equal64 n 0u64 {}; use add_zero j0; show j ≡ j0;
        if q =? x0 { use equal64 q x0 {}; use part_same t x0 x;
          show q - p ≡ j; show x ≡ f (q - p) (array_get t q);
          show q ≤ x0; show p + j0 ≤ q; show in_columns p j0 n q ≡ true;
          show array_get t' q ≡ x;
          show change_row m j0 f lo hi t p h1 h2 k h ≡ t'; qed } else {
          use part_other t x0 x q (fun e { use same64 q; ✂ });
          if x0 ≤ q { if q ≤ x0 { use leq_anti64 q x0 {} {}; use same64 q; ✂ } else { qed } } else { qed }
        }
      l + 1u64 →
        use pred_leq n (m - j0) {} {};
        let e = previous_cell p j0 n {} {} {}; use e.eq; use e.lt; let x1 = p + (j0 + l.int);
        use change_row_law m j0 f lo hi t' p {} h2 l {} q {} {};
        if q =? x0 {
          use equal64 q x0 {}; use part_same t x0 x; use lt_not_leq64 x1 x0 {};
          use leq_first p j0 n {} {}; qed
        } else {
          use part_other t x0 x q (fun e { use same64 q; ✂ });
          if q ≤ x1 { use lt_leq x1 x0 {}; use leq_trans64 q x1 x0 {} {}; qed } else {
            if q ≤ x0 { use next_leq x1 q {} {}; use leq_anti64 q x0 {} {}; use same64 q; ✂ } else { qed }
          }
        }
    }
  }

//// The rows /////////////////////////////////////////////////////////////////

// Two different rows have no common cell.
val rows_apart : ∀n m i k j∈uint64, shape⟨n,m⟩ ⇒ i < k ⇒ k ≤ n ⇒ j ≤ m ⇒
    cell_index m i j < row_start m k = fun n m i k j h h1 h2 h3 {
  let s = row_start m (i + 1u64); let q = cell_index m i m; use leq_refl64 i;
  use split_rows n m i i k {} {} {} {}; use lt_leq i k {}; use leq_trans64 i k n {} {};
  use cell_leq n m i i j {} {} {} {};
  use lt_pos (row_start m i) s {}; use pos_leq_one s {}; use sub_lt s 1u64 {} {};
  use next_index i k {}; use row_leq n m (i + 1u64) k {} {} {};
  use leq_lt_trans64 (cell_index m i j) q s {} {};
  use lt_leq_trans64 (cell_index m i j) s (row_start m k) {} {}; qed }

val between_columns : ∀p m j0 j∈uint64, p ≤ p + m ⇒ j0 ≤ m ⇒ j ≤ m ⇒
    in_columns p j0 (m - j0) (p + j) ≡ (j0 ≤ j) = fun p m j0 j h h1 h2 {
  use sub_add m j0; use add_comm j0 (m - j0); use leq_refl64 m;
  use add_no_carry p j m {} {}; use add_no_carry p j0 m {} {}; use add_no_carry p m m {} {};
  let a = to_nat p; let b = to_nat j; let c = to_nat m; let d = to_nat j0;
  use leq_nat (p + j) (p + m); use leq_nat (p + j0) (p + j); use leq_nat j m; use leq_nat j0 j;
  use leq_refl a; use leq_add a b a c {} {};
  if j0 ≤ j { use leq_add a d a b {} {}; qed } else {
    use nat_not_leq_lt b d {}; use lt_add a b d {}; use lt_not_leq (a +ₙ b) (a +ₙ d) {}; qed }
}

val previous_index : ∀i e∈uint64, (e =? 0u64) ≡ false ⇒ i ≤ i + e ⇒ i + (e - 1u64) < i + e = fun i e h1 h2 {
  let l = e - 1u64; let x = i + e; use sub_add e 1u64; use add_assoc i l 1u64; use add_sub (i + l) 1u64;
  use dec64 e {}; use add_nat i e {}; use add_n_succ (to_nat i) (to_nat l);
  use to_nat_zero; use lt_nat 0u64 x; use pos_leq_one x {}; use sub_lt x 1u64 {} {}; qed }

val leq_next : ∀i c n∈uint64, i ≤ c ⇒ c < n ⇒ i < c + 1u64 = fun i c n h1 h2 {
  use next_index c n {}; use leq_lt_trans64 i c (c + 1u64) {} {}; qed }

// The new content of a cell, for the rows which are changed.
val new_cell : ∀a, uint64 ⇒ uint64 ⇒ (uint64 ⇒ uint64 ⇒ a ⇒ a) ⇒ uint64 ⇒ uint64 ⇒ a ⇒ a =
  fun last j0 f i j x { if i ≤ last { if j0 ≤ j { f i j x } else { x } } else { x } }

// The change of one row, seen from any cell.
val one_row_law : ∀a, ∀n m∈uint64, shape⟨n,m⟩ ⇒ ∀j0∈upto⟨m⟩, ∀g∈(upto⟨m⟩ ⇒ a ⇒ a), ∀i0 i1∈uint64,
    i0 ≤ i1 ⇒ i1 ≤ n ⇒ ∀t∈rows⟨a,m,i0,i1⟩, ∀k∈uint64, i0 ≤ k ⇒ k ≤ i1 ⇒
    ∀h1∈(row_start m i0 ≤ row_start m k), ∀h2∈in_row⟨row_start m k,m,cell_index m i1 m⟩,
    ∀i j∈uint64, i0 ≤ i ⇒ i ≤ i1 ⇒ j ≤ m ⇒
    array_get (change_row m j0 g (row_start m i0) (cell_index m i1 m) t (row_start m k) h1 h2
                 (sized (m - j0)) {}) (cell_index m i j)
      ≡ (if i =? k { if j0 ≤ j { g j (array_get t (cell_index m i j)) } else { array_get t (cell_index m i j) } }
         else { array_get t (cell_index m i j) }) =
  fun n m h j0 g i0 i1 c1 c2 t k c3 c4 h1 h2 i j c5 c6 c7 {
    let w = m - j0; let p = row_start m k; let q = cell_index m i j; use leq_refl64 w; use leq_refl64 m;
    let lo = row_start m i0; let hi = cell_index m i1 m;
    use cell_leq n m i i1 j {} {} {} {}; use leq_trans64 i i1 n {} {}; use leq_trans64 k i1 n {} {};
    use row_leq n m i0 i {} {} {}; use leq_trans64 lo (row_start m i) q {} {};
    use change_row_law m j0 g lo hi t p h1 h2 (sized w) {} q {} {};
    use sub_add m j0; use add_comm j0 w; use leq_refl64 k; use leq_refl64 i;
    use cell_leq n m k k m {} {} {} {}; use between_columns p m j0 j {} {} {};
    if i =? k { use equal64 i k {}; use add_comm p j; use add_sub j p; qed } else {
      if i < k {
        // [q] is before the row
        use rows_apart n m i k j {} {} {} {}; use cell_leq n m k k j0 {} {} {} {};
        use lt_leq_trans64 q p (p + j0) {} {}; use lt_not_leq64 q (p + j0) {}; qed
      } else {
        use not_lt_leq i k {}; use strict k i {} {};
        use rows_apart n m k i m {} {} {} {}; use cell_leq n m i i j {} {} {} {};
        use lt_leq_trans64 (cell_index m k m) (row_start m i) q {} {};
        use lt_not_leq64 (cell_index m k m) q {}; qed
      }
    }
  }

val old_cell : ∀a, ∀n m i0 i1∈uint64, ∀t∈rows⟨a,m,i0,i1⟩, ∀i j∈uint64, shape⟨n,m⟩ ⇒ i0 ≤ i ⇒ i ≤ i1 ⇒
    i1 ≤ n ⇒ j ≤ m ⇒ ∃x, x∈(a | array_get t (cell_index m i j) ≡ x) = fun n m i0 i1 t i j h c1 c2 c3 c4 {
  let q = cell_index m i j; let lo = row_start m i0; use leq_trans64 i i1 n {} {};
  use cell_leq n m i i1 j {} {} {} {}; use row_leq n m i0 i {} {} {};
  use leq_trans64 lo (row_start m i) q {} {}; use inside_bounds lo (cell_index m i1 m) t q {} {};
  use get_part t q; part_get t q }

val rec change_rows_law : ∀a, ∀n m∈uint64, ∀h∈shape⟨n,m⟩, ∀j0∈upto⟨m⟩,
    ∀f∈(upto⟨n⟩ ⇒ upto⟨m⟩ ⇒ a ⇒ a), ∀i0 i1∈uint64, ∀h1∈(i0 ≤ i1), ∀h2∈(i1 ≤ n), ∀t∈rows⟨a,m,i0,i1⟩,
    ∀o, ∀d∈sized64⟨o⟩, ∀hd∈(d.int ≤ i1 - i0), ∀i j∈uint64, i0 ≤ i ⇒ i ≤ i1 ⇒ j ≤ m ⇒
    array_get (change_rows n m h j0 f i0 i1 h1 h2 t d hd) (cell_index m i j)
      ≡ new_cell (i0 + d.int) j0 f i j (array_get t (cell_index m i j)) =
  fun n m h j0 f i0 i1 h1 h2 t d hd i j c1 c2 c3 {
    let e = d.int; let k = i0 + e; use shift_leq i0 i1 e {} {}; use leq_trans64 k i1 n {} {};
    use row_leq n m i0 k {} {} {};
    let g : in_row⟨row_start m k,m,cell_index m i1 m⟩ = fun j { cell_leq n m k i1 j {} {} {} {} };
    let w = m - j0; use leq_refl64 w; let fk = f k; let q = cell_index m i j;
    let x = old_cell n m i0 i1 t i j {} {} {} {} {};
    let t1 = change_row m j0 fk (row_start m i0) (cell_index m i1 m) t (row_start m k) {} g (sized w) {};
    use one_row_law n m {} j0 fk i0 i1 {} {} t k {} {} {} g i j {} {} {}; use leq_refl64 k;
    case d {
      0u64     →
        use equal64 e 0u64 {}; use add_zero i0;
        if i =? k { use equal64 i k {};
          show array_get t1 q ≡ (if j0 ≤ j { f i j x } else { x });
          qed } else {
          if i ≤ k { use leq_anti64 i k {} {}; use same64 i; ✂ } else { qed } }
      l + 1u64 →
        use pred_leq e (i1 - i0) {} {};
        use change_rows_law n m {} j0 f i0 i1 {} {} t1 l {} i j {} {} {};
        let k1 = i0 + l.int; use sub_add e 1u64; use add_assoc i0 l.int 1u64;
        use previous_index i0 e {} {}; use lt_not_leq64 k1 k {};
        let x1 = old_cell n m i0 i1 t1 i j {} {} {} {} {};
        if i =? k { use equal64 i k {}; show x1 ≡ (if j0 ≤ j { f i j x } else { x }); qed } else {
          show x1 ≡ x;
          if i ≤ k1 { use lt_leq k1 k {}; use leq_trans64 i k1 k {} {}; qed } else {
            if i ≤ k { use next_leq k1 i {} {}; use leq_anti64 i k {} {}; use same64 i; ✂ } else { qed }
          }
        }
    }
  }

//// Several tasks ////////////////////////////////////////////////////////////

open par_rows
val rec par_rows_law : ∀a, ∀al∈(∀p:τ, aligned⟨a,p⟩), ∀o, ∀d∈sized64⟨o⟩, ∀n m∈uint64, ∀h∈shape⟨n,m⟩,
    ∀j0∈upto⟨m⟩, ∀f∈(upto⟨n⟩ ⇒ upto⟨m⟩ ⇒ a ⇒ a), ∀i0 i1∈uint64, ∀h1∈(i0 ≤ i1), ∀h2∈(i1 ≤ n),
    ∀t∈rows⟨a,m,i0,i1⟩, ∀i j∈uint64, i0 ≤ i ⇒ i ≤ i1 ⇒ j ≤ m ⇒
    array_get (par_rows al d n m h j0 f i0 i1 h1 h2 t) (cell_index m i j)
      ≡ new_cell i1 j0 f i j (array_get t (cell_index m i j)) =
  fun al d n m h j0 f i0 i1 h1 h2 t i j c1 c2 c3 {
    let c = i0 + (i1 - i0) / 2u64; let z = i1 - i0; use leq_refl64 z;
    use sub_add i1 i0; use add_comm i0 z;
    let q = cell_index m i j; let x = old_cell n m i0 i1 t i j {} {} {} {} {};
    use change_rows_law n m {} j0 f i0 i1 {} {} t (sized z) {} i j {} {} {};
    case d {
      0u64     →
        show i0 + z ≡ i1;
        let u = change_rows n m {} j0 f i0 i1 {} {} t (sized z) {};
        show array_get u q ≡ new_cell i1 j0 f i j x;
        show par_rows al d n m h j0 f i0 i1 h1 h2 t ≡ u; qed
      e + 1u64 →
        if i0 ≤ c && c < i1 {
          let k = c + 1u64;
          let lo = row_start m i0; let s = row_start m k; let hi = cell_index m i1 m;
          use split_rows n m i0 c i1 {} {} {} {}; use next_index c i1 {};
          use lt_leq c i1 {}; use leq_trans64 c i1 n {} {}; use lt_leq lo s {};
          use bounds_left t lo hi {} s {} al; use bounds_right t lo hi {} s {} al;
          use cell_leq n m i i1 j {} {} {} {}; use leq_trans64 i i1 n {} {}; use row_leq n m i0 i {} {} {};
          use leq_trans64 lo (row_start m i) q {} {}; use inside_bounds lo hi t q {} {};
          use leq_trans64 k i1 n {} {};
          let l0 = part_left t s al; let r0 = part_right t s al;
          let l = par_rows al e n m {} j0 f i0 c {} {} l0;
          let r = par_rows al e n m {} j0 f k i1 {} {} r0;
          if i ≤ c {
            use leq_next i c i1 {} {}; use rows_apart n m i k j {} {} {} {}; use get_left t s al q {};
            use par_rows_law al e n m {} j0 f i0 c {} {} l0 i j {} {} {};
            use cell_leq n m i c j {} {} {} {}; use inside_bounds lo (cell_index m c m) l q {} {};
            use get_join_left l r lo s hi {} {} {} q; qed
          } else {
            use not_leq_lt c i {}; use next_index c i {}; use row_leq n m k i {} {} {};
            use leq_trans64 s (row_start m i) q {} {}; use get_right t s al q {};
            use par_rows_law al e n m {} j0 f k i1 {} {} r0 i j {} {} {};
            use inside_bounds s hi r q {} {};
            use get_join_right l r lo s hi {} {} {} q; qed
          }
        } else {
          show i0 + z ≡ i1;
          let u = change_rows n m {} j0 f i0 i1 {} {} t (sized z) {};
          show array_get u q ≡ new_cell i1 j0 f i j x; qed
        }
    }
  }

//// Matrices /////////////////////////////////////////////////////////////////

val rec lt_succ_leq : ∀m n∈nat, m <ₙ S[n] ⇒ m ≤ₙ n = fun m n h {
  case m { Zero → zero_leq n
         | S[p] → case n { Zero → case p { Zero → ✂ | S[_] → ✂ } | S[q] → use lt_succ_leq p q {}; qed } } }
val rec cancel_left : ∀c a b∈nat, c +ₙ a ≤ₙ c +ₙ b ⇒ a ≤ₙ b = fun c a b h {
  case c { Zero → qed | S[c] → use cancel_left c a b {}; qed } }
val rec succ_not_leq : ∀n∈nat, (S[n] ≤ₙ n) ≡ false = fun n {
  case n { Zero → qed | S[p] → use succ_not_leq p; qed } }

// Any index of the array is the one of a cell.
type position⟨n,m,q⟩ = ∃i j, { i : i∈upto⟨n⟩ ; j : j∈upto⟨m⟩ ; eq : q ≡ cell_index m i j }
val find_position : ∀n m q∈uint64, shape⟨n,m⟩ ⇒ q ≤ cell_index m n m ⇒ position⟨n,m,q⟩ = fun n m q h hq {
  let w = m + 1u64; let i = q / w; let j = q % w;
  let a = to_nat i; let b = to_nat w; let c = to_nat j; let e = to_nat n; let g = to_nat m;
  use div_mod_nat q w; use mod_lt q w; use to_nat_succ w {}; use add_sub m 1u64; show b ≡ S[g];
  use lt_nat j w; use leq_nat j m; use lt_succ_leq c g {};
  // [i] is at most [n]
  use leq_refl64 n; use row_nat n m n {} {}; let r = row_start m n;
  use add_nat r m {}; use leq_nat q (r + m); use leq_nat i n;
  if i ≤ n {
    use row_nat n m i {} {}; let p = row_start m i; use leq_refl64 i; use leq_refl64 m;
    use cell_leq n m i i m {} {} {} {}; use add_no_carry p j m {} {};
    let q1 = cell_index m i j; show to_nat q ≡ to_nat q1; use to_nat_inj q q1 {}; { i = i, j = j, eq = {} }
  } else {
    use not_leq_succ a e {};
    use leq_refl b; use leq_mul S[e] b a b {} {}; use leq_add_l c (a *ₙ b); use nat_add_comm c (a *ₙ b);
    let x = a *ₙ b; let y = e *ₙ b;
    use nat_leq_trans x (x +ₙ c) (y +ₙ g) {} {}; use nat_leq_trans (b +ₙ y) x (y +ₙ g) {} {};
    use nat_add_comm b y; use cancel_left y b g {}; use succ_not_leq g; ✂
  }
}

// Two matrices with the same cells are equal.
val matrix_ext : ∀a, ∀n m∈uint64, ∀t u∈matrix⟨a,n,m⟩,
    (∀i∈upto⟨n⟩, ∀j∈upto⟨m⟩, array_get t (cell_index m i j) ≡ array_get u (cell_index m i j)) ⇒ t ≡ u =
  fun n m t u h {
    let same : (∀q∈index⟨uint64,t⟩, array_get t q ≡ array_get u q) = fun q {
      use inside_law t q; let p = find_position n m q {} {}; use p.eq; h p.i p.j };
    array_ext t u {} {} same
  }

val get_law : ∀a, ∀n m∈uint64, ∀t∈matrix⟨a,n,m⟩, ∀i∈upto⟨n⟩, ∀j∈upto⟨m⟩,
    matrix_get n m t i j ≡ array_get t (cell_index m i j) = fun n m t i j {
  use leq_refl64 n; use cell_leq n m i n j {} {} {} {};
  let p = cell_index m i j; use inside_law t p; use zero_leq64 p; qed }

// The contents after [matrix_change].
val matrix_change_law : ∀a, ∀al∈(∀p:τ, aligned⟨a,p⟩), ∀d n m∈uint64, ∀f∈(upto⟨n⟩ ⇒ upto⟨m⟩ ⇒ a ⇒ a),
    ∀t∈matrix⟨a,n,m⟩, ∀i∈upto⟨n⟩, ∀j∈upto⟨m⟩,
    array_get (matrix_change al d n m f t) (cell_index m i j) ≡ f i j (matrix_get n m t i j) =
  fun al d n m f t i j {
    let hi = cell_index m n m; let q = cell_index m i j; let x = matrix_get n m t i j;
    use zero_leq64 m; use zero_leq64 n; use zero_leq64 i; use zero_leq64 j; use leq_refl64 n; use row_zero n m {};
    let r = par_rows al (sized d) n m {} 0u64 f 0u64 n {} {} t;
    use bounds_array r 0u64 hi {}; use par_rows_law al (sized d) n m {} 0u64 f 0u64 n {} {} t i j {} {} {};
    use cell_leq n m i n j {} {} {} {}; use zero_leq64 q; use inside_bounds 0u64 hi r q {} {};
    use get_array r 0u64 hi {} q; qed
  }
// The number of tasks does not change the result.
val matrix_change_tasks : ∀a, ∀al∈(∀p:τ, aligned⟨a,p⟩), ∀d e n m∈uint64, ∀f∈(upto⟨n⟩ ⇒ upto⟨m⟩ ⇒ a ⇒ a),
    ∀t∈matrix⟨a,n,m⟩, matrix_change al d n m f t ≡ matrix_change al e n m f t =
  fun al d e n m f t {
    let u = matrix_change al d n m f t; let v = matrix_change al e n m f t;
    let same : (∀i∈upto⟨n⟩, ∀j∈upto⟨m⟩, array_get u (cell_index m i j) ≡ array_get v (cell_index m i j)) =
      fun i j { use matrix_change_law al d n m f t i j; use matrix_change_law al e n m f t i j; qed };
    matrix_ext n m u v same
  }

// The same for [matrix_change_after]: only the cells after the row [k] and from the column [j0] change.
val matrix_after_law : ∀a, ∀al∈(∀p:τ, aligned⟨a,p⟩), ∀d n m k∈uint64, ∀j0∈upto⟨m⟩,
    ∀f∈(upto⟨n⟩ ⇒ upto⟨m⟩ ⇒ a ⇒ a), ∀t∈matrix⟨a,n,m⟩, ∀i∈upto⟨n⟩, ∀j∈upto⟨m⟩,
    array_get (matrix_change_after al d n m k j0 f t) (cell_index m i j)
      ≡ (if k < i { if j0 ≤ j { f i j (matrix_get n m t i j) } else { matrix_get n m t i j } }
         else { matrix_get n m t i j }) =
  fun al d n m k j0 f t i j {
    let q = cell_index m i j; let x = matrix_get n m t i j; let hi = cell_index m n m;
    use zero_leq64 n; use zero_leq64 i; use leq_refl64 n; use row_zero n m {};
    use cell_leq n m i n j {} {} {} {}; use zero_leq64 q; use inside_bounds 0u64 hi t q {} {}; use zero_leq64 k;
    if k < n {
      let c = k + 1u64; let s = row_start m c;
      use split_rows n m 0u64 k n {} {} {} {}; use next_index k n {}; use lt_leq 0u64 s {};
      use bounds_left t 0u64 hi {} s {} al; use bounds_right t 0u64 hi {} s {} al;
      let l = part_left t s al; let r0 = part_right t s al;
      let r = par_rows al (sized d) n m {} j0 f c n {} {} r0;
      use bounds_join l r 0u64 s hi {} {} {} {};
      let u = part_join l r 0u64 s hi {} {} {};
      use bounds_array u 0u64 hi {}; use inside_bounds 0u64 hi u q {} {}; use get_array u 0u64 hi {} q;
      use lt_leq k n {};
      if k < i {
        use next_index k i {}; use row_leq n m c i {} {} {}; use leq_trans64 s (row_start m i) q {} {};
        use get_right t s al q {}; use par_rows_law al (sized d) n m {} j0 f c n {} {} r0 i j {} {} {};
        use inside_bounds s hi r q {} {}; use get_join_right l r 0u64 s hi {} {} {} q; qed
      } else {
        use not_lt_leq k i {}; use leq_next i k n {} {}; use rows_apart n m i c j {} {} {} {};
        use get_left t s al q {}; use leq_refl64 k; use cell_leq n m i k j {} {} {} {};
        use inside_bounds 0u64 (cell_index m k m) l q {} {}; use get_join_left l r 0u64 s hi {} {} {} q; qed
      }
    } else {
      use not_lt_leq k n {}; use leq_trans64 i n k {} {};
      if k < i { lt_absurd64 k i {} {} } else { qed }
    }
  }
val matrix_after_get : ∀a, ∀al∈(∀p:τ, aligned⟨a,p⟩), ∀d n m k∈uint64, ∀j0∈upto⟨m⟩,
    ∀f∈(upto⟨n⟩ ⇒ upto⟨m⟩ ⇒ a ⇒ a), ∀t∈matrix⟨a,n,m⟩, ∀i∈upto⟨n⟩, ∀j∈upto⟨m⟩,
    matrix_get n m (matrix_change_after al d n m k j0 f t) i j
      ≡ (if k < i { if j0 ≤ j { f i j (matrix_get n m t i j) } else { matrix_get n m t i j } }
         else { matrix_get n m t i j }) = fun al d n m k j0 f t i j {
  let u = matrix_change_after al d n m k j0 f t; let x = matrix_get n m t i j;
  use matrix_after_law al d n m k j0 f t i j; get_law n m u i j; qed }
val matrix_after_tasks : ∀a, ∀al∈(∀p:τ, aligned⟨a,p⟩), ∀d e n m k∈uint64, ∀j0∈upto⟨m⟩,
    ∀f∈(upto⟨n⟩ ⇒ upto⟨m⟩ ⇒ a ⇒ a), ∀t∈matrix⟨a,n,m⟩,
    matrix_change_after al d n m k j0 f t ≡ matrix_change_after al e n m k j0 f t =
  fun al d e n m k j0 f t {
    let u = matrix_change_after al d n m k j0 f t; let v = matrix_change_after al e n m k j0 f t;
    let same : (∀i∈upto⟨n⟩, ∀j∈upto⟨m⟩, array_get u (cell_index m i j) ≡ array_get v (cell_index m i j)) =
      fun i j { use matrix_after_law al d n m k j0 f t i j; use matrix_after_law al e n m k j0 f t i j; qed };
    matrix_ext n m u v same
  }
close change_row change_rows par_rows

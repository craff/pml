// Arrays with two dimensions, in a single array. The row is from 0 to [n] and the column from
// 0 to [m]: there is no test for the indexes which are proved to be in these intervals.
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

//// The index of a cell /////////////////////////////////////////////////////

// The first index of a row, and the one of a cell.
val row_start : uint64 ⇒ uint64 ⇒ uint64 = fun m i { i * (m + 1u64) }
val cell_index : uint64 ⇒ uint64 ⇒ uint64 ⇒ uint64 = fun m i j { row_start m i + j }

// The number of cells is a machine integer.
type shape⟨n:τ,m:τ⟩ = (({} | (0u64 < m + 1u64) ≡ true) | (n * (m + 1u64)) / (m + 1u64) ≡ n)
  | (n * (m + 1u64) ≤ n * (m + 1u64) + m) ≡ true

val rec nat_mono : ∀a b m∈nat, a ≤ₙ b ⇒ m ≤ₙ (b +ₙ m) -ₙ a = fun a b m h {
  case a {
    Zero → use leq_add_l b m; let s = b +ₙ m; case s { Zero → qed | S[_] → qed }
    S[a] → case b { Zero → ✂ | S[b] → use nat_mono a b m {}; qed }
  }
}

// If [n * w] does not overflow, the smaller multiples of [w] neither.
val rec mul_smaller : ∀d∈nat, ∀i n∈uint64, ∀w∈pos64, to_nat n ≡ d +ₙ to_nat i ⇒
    (n * w) / w ≡ n ⇒ to_nat (i * w) ≡ to_nat i *ₙ to_nat w =
  fun d i n w h1 h2 {
    case d {
      Zero → use to_nat_inj n i {}; use mul_nat n w {}; qed
      S[d] →
        let k = i + 1u64;
        use leq_add_l d (to_nat i); use leq_lt_succ (to_nat i) (d +ₙ to_nat i) {};
        use lt_nat i n; use next_index i n {}; use lt_leq i k {};
        use add_nat i 1u64 {}; use to_nat_one;
        use add_n_succ (to_nat i) 0; use add_n_zero (to_nat i); use add_n_succ d (to_nat i);
        use mul_smaller d k n w {} {};
        use mul_comm k w; use mul_dist w i 1u64; use mul_one w; use mul_comm i w;
        use add_sub (i * w) w;
        let a = to_nat i *ₙ to_nat w; let b = to_nat w;
        use nat_add_comm b a; use leq_add_l a b; use leq_nat w (k * w);
        use sub_nat (k * w) w {}; use add_minus_same a b; qed
    }
  }

val rec minus_split : ∀a b∈nat, a ≤ₙ b ⇒ b ≡ (b -ₙ a) +ₙ a = fun a b h {
  case a {
    Zero → use add_n_zero b; case b { Zero → qed | S[_] → qed }
    S[a] → case b { Zero → ✂ | S[b] → use minus_split a b {}; use add_n_succ (b -ₙ a) a; qed }
  }
}
// If [r + m] does not overflow, neither does [q + m].
val no_carry_leq : ∀q r m∈uint64, q ≤ r ⇒ r ≤ r + m ⇒
    (q ≤ q + m) ≡ true | to_nat (q + m) ≡ to_nat q +ₙ to_nat m = fun q r m h1 h2 {
  let c = r + m; let d = c - q;
  use leq_trans64 q r c {} {}; use add_nat r m {}; use leq_nat q r;
  use nat_mono (to_nat q) (to_nat r) (to_nat m) {}; use sub_nat c q {}; use leq_nat m d;
  use shift_leq q c m {} {}; use add_nat q m {}; qed }

val row_nat : ∀n m i∈uint64, shape⟨n,m⟩ ⇒ i ≤ n ⇒
    to_nat (row_start m i) ≡ to_nat i *ₙ to_nat (m + 1u64) =
  fun n m i h hi {
    use leq_nat i n; use minus_split (to_nat i) (to_nat n) {};
    mul_smaller (to_nat n -ₙ to_nat i) i n (m + 1u64) {} {}
  }

val row_zero : ∀n m∈uint64, shape⟨n,m⟩ ⇒ row_start m 0u64 ≡ 0u64 = fun n m h {
  use zero_leq64 n; use row_nat n m 0u64 {} {}; use to_nat_zero;
  to_nat_inj (row_start m 0u64) 0u64 {} }
val row_leq : ∀n m i k∈uint64, shape⟨n,m⟩ ⇒ i ≤ k ⇒ k ≤ n ⇒ row_start m i ≤ row_start m k =
  fun n m i k h h1 h2 {
    use leq_trans64 i k n {} {}; use row_nat n m i {} {}; use row_nat n m k {} {};
    let w = to_nat (m + 1u64);
    use leq_nat i k; use leq_refl w; use leq_mul (to_nat i) w (to_nat k) w {} {};
    use leq_nat (row_start m i) (row_start m k); qed
  }

// A cell of the row [i] is before the last cell of the row [k].
val cell_leq : ∀n m i k j∈uint64, shape⟨n,m⟩ ⇒ i ≤ k ⇒ k ≤ n ⇒ j ≤ m ⇒
    (row_start m i ≤ cell_index m i j && cell_index m i j ≤ cell_index m k m) =
  fun n m i k j h h1 h2 h3 {
    let p = row_start m i; let q = row_start m k; let r = row_start m n;
    use row_leq n m i k {} {} {}; use leq_refl64 n; use row_leq n m k n {} {} {};
    use no_carry_leq q r m {} {}; use leq_trans64 p q (q + m) {} {};
    use leq_nat p q; use nat_mono (to_nat p) (to_nat q) (to_nat m) {};
    use sub_nat (q + m) p {}; use leq_nat m ((q + m) - p);
    use leq_trans64 j m ((q + m) - p) {} {};
    shift_leq p (q + m) j {} {}
  }

//// Matrices ////////////////////////////////////////////////////////////////

type matrix⟨a,n,m⟩ = ∃t, t∈(((((array⟨uint64,a⟩ | array_min t ≡ 0u64)
  | array_max t ≡ cell_index m n m) | (0u64 < m + 1u64) ≡ true)
  | (n * (m + 1u64)) / (m + 1u64) ≡ n) | (n * (m + 1u64) ≤ n * (m + 1u64) + m) ≡ true)

val matrix_get : ∀a, ∀n m∈uint64, matrix⟨a,n,m⟩ ⇒ upto⟨n⟩ ⇒ upto⟨m⟩ ⇒ a = fun n m t i j {
  use leq_refl64 n; use cell_leq n m i n j {} {} {} {};
  let p = cell_index m i j; use inside_law t p; use zero_leq64 p;
  array_get t p }

val matrix_init : ∀a, ∀n m∈uint64, shape⟨n,m⟩ ⇒ (uint64 ⇒ uint64 ⇒ a) ⇒ matrix⟨a,n,m⟩ =
  fun n m h f {
    let last = cell_index m n m; let w = m + 1u64;
    vector_init last (fun p { f (p / w) (p % w) })
  }

//// Changes in place ////////////////////////////////////////////////////////

// The cells of a row from the column [j0 + k] to [j0]. The row starts at the index [p].
type in_row⟨p:τ,m:τ,hi:τ⟩ = ∀j∈upto⟨m⟩, (p ≤ p + j && p + j ≤ hi)
val rec #loop change_row : ∀a, ∀m∈uint64, ∀j0∈upto⟨m⟩, (upto⟨m⟩ ⇒ a ⇒ a) ⇒ ∀lo hi∈uint64,
    between_part⟨a,lo,hi⟩ ⇒ ∀p∈uint64, lo ≤ p ⇒ in_row⟨p,m,hi⟩ ⇒
    ∀o, ∀k∈sized64⟨o⟩, k.int ≤ m - j0 ⇒ between_part⟨a,lo,hi⟩ =
  fun m j0 f lo hi t p h1 h2 k h {
    let j = j0 + k.int; let q = p + j; use shift_leq j0 m k.int {} {};
    use h2 j; use leq_trans64 lo p q {} {}; use inside_bounds lo hi t q {} {};
    let x = f j (part_get t q);
    use min_part t q x; use max_part t q x;
    let t' = part_update t q x;
    case k {
      0u64     → t'
      l + 1u64 → use pred_leq k.int (m - j0) {} {}; change_row m j0 f lo hi t' p {} h2 l {}
    }
  }

// The rows from [i0 + d] to [i0], in a part which contains the rows from [i0] to [i1].
type rows⟨a,m,i0,i1⟩ = between_part⟨a,row_start m i0,cell_index m i1 m⟩
val rec #loop change_rows : ∀a, ∀n m∈uint64, shape⟨n,m⟩ ⇒ upto⟨m⟩ ⇒
    (upto⟨n⟩ ⇒ upto⟨m⟩ ⇒ a ⇒ a) ⇒ ∀i0 i1∈uint64, i0 ≤ i1 ⇒ i1 ≤ n ⇒ rows⟨a,m,i0,i1⟩ ⇒
    ∀o, ∀d∈sized64⟨o⟩, d.int ≤ i1 - i0 ⇒ rows⟨a,m,i0,i1⟩ =
  fun n m h j0 f i0 i1 h1 h2 t d hd {
    let i = i0 + d.int; use shift_leq i0 i1 d.int {} {}; use leq_trans64 i i1 n {} {};
    use row_leq n m i0 i {} {} {};
    let g : in_row⟨row_start m i,m,cell_index m i1 m⟩ = fun j { cell_leq n m i i1 j {} {} {} {} };
    let w = m - j0; use leq_refl64 w;
    let t = change_row m j0 (f i) (row_start m i0) (cell_index m i1 m) t (row_start m i) {} g (sized w) {};
    case d {
      0u64     → t
      e + 1u64 → use pred_leq d.int (i1 - i0) {} {}; change_rows n m {} j0 f i0 i1 {} {} t e {}
    }
  }

// Two parts, of the rows from [i0] to [c] and of the rows from [c + 1] to [i1].
type split⟨n,m,i0,c,i1⟩ = cuts⟨row_start m i0,row_start m (c + 1u64),cell_index m i1 m⟩
  | row_start m (c + 1u64) - 1u64 ≡ cell_index m c m
val split_rows : ∀n m i0 c i1∈uint64, shape⟨n,m⟩ ⇒ i0 ≤ c ⇒ c < i1 ⇒ i1 ≤ n ⇒
    split⟨n,m,i0,c,i1⟩ =
  fun n m i0 c i1 h h1 h2 h3 {
    let k = c + 1u64; let w = m + 1u64; let s = row_start m k; let q = row_start m c;
    use next_index c i1 {}; use leq_trans64 k i1 n {} {}; use lt_leq c i1 {};
    use leq_trans64 c i1 n {} {};
    // the last cell of the row [c]
    use mul_comm k w; use mul_dist w c 1u64; use mul_one w; use mul_comm c w;
    use add_assoc q m 1u64; use add_sub (q + m) 1u64;
    // [s] is not 0
    use row_nat n m k {} {}; use lt_pos c k {}; use to_nat_succ k {}; use add_sub c 1u64;
    use leq_add_l (to_nat c *ₙ to_nat w) (to_nat w);
    use nat_add_comm (to_nat c *ₙ to_nat w) (to_nat w); use leq_nat w s;
    use lt_leq_trans64 0u64 w s {} {}; use pos_leq_one s {}; use sub_lt s 1u64 {} {};
    use leq_refl64 m; use cell_leq n m i0 c m {} {} {} {};
    use leq_trans64 (row_start m i0) (cell_index m i0 m) (cell_index m c m) {} {};
    use leq_lt_trans64 (row_start m i0) (cell_index m c m) s {} {};
    use cell_leq n m k i1 m {} {} {} {};
    use leq_trans64 s (cell_index m k m) (cell_index m i1 m) {} {};
    qed
  }
close change_row change_rows

// A new value for all the cells from the row [i0] to [i1] and from the column [j0], with at most 2^d tasks. [al] tells
// that two tasks never write in the same byte.
val rec par_rows : ∀a, (∀p:τ, aligned⟨a,p⟩) ⇒ ∀o, sized64⟨o⟩ ⇒ ∀n m∈uint64, shape⟨n,m⟩ ⇒
    upto⟨m⟩ ⇒ (upto⟨n⟩ ⇒ upto⟨m⟩ ⇒ a ⇒ a) ⇒ ∀i0 i1∈uint64, i0 ≤ i1 ⇒ i1 ≤ n ⇒ rows⟨a,m,i0,i1⟩ ⇒
    rows⟨a,m,i0,i1⟩ =
  fun al d n m h j0 f i0 i1 h1 h2 t {
    let c = i0 + (i1 - i0) / 2u64;
    let z = i1 - i0; use leq_refl64 z;
    case d {
      0u64     → change_rows n m {} j0 f i0 i1 {} {} t (sized z) {}
      e + 1u64 →
        if i0 ≤ c && c < i1 {
          let k = c + 1u64;
          let lo = row_start m i0; let s = row_start m k; let hi = cell_index m i1 m;
          use split_rows n m i0 c i1 {} {} {} {}; use next_index c i1 {};
          use lt_leq c i1 {}; use leq_trans64 c i1 n {} {}; use lt_leq lo s {};
          use bounds_left t lo hi {} s {} al; use bounds_right t lo hi {} s {} al;
          let l = part_left t s al; let r = part_right t s al;
          let l = parallel { par_rows al e n m {} j0 f i0 c {} {} l };
          let r = par_rows al e n m {} j0 f k i1 {} {} r;
          let l = force l;
          use bounds_join l r lo s hi {} {} {} {};
          part_join l r lo s hi {} {} {}
        } else { change_rows n m {} j0 f i0 i1 {} {} t (sized z) {} }
    }
  }
close par_rows

// The cell [x] of the row [i] and of the column [j] becomes [f i j x].
val matrix_change : ∀a, (∀p:τ, aligned⟨a,p⟩) ⇒ uint64 ⇒ ∀n m∈uint64,
    (upto⟨n⟩ ⇒ upto⟨m⟩ ⇒ a ⇒ a) ⇒ matrix⟨a,n,m⟩ ⇒ matrix⟨a,n,m⟩ =
  fun al d n m f t {
    let hi = cell_index m n m;
    use zero_leq64 m; use zero_leq64 n; use leq_refl64 n; use row_zero n m {};
    let r = par_rows al (sized d) n m {} 0u64 f 0u64 n {} {} t;
    use bounds_array r 0u64 hi {};
    part_array r 0u64 hi {}
  }

// The same for the cells which are after the row [k], and from the column [j0].
val matrix_change_after : ∀a, (∀p:τ, aligned⟨a,p⟩) ⇒ uint64 ⇒ ∀n m∈uint64, uint64 ⇒ upto⟨m⟩ ⇒
    (upto⟨n⟩ ⇒ upto⟨m⟩ ⇒ a ⇒ a) ⇒ matrix⟨a,n,m⟩ ⇒ matrix⟨a,n,m⟩ =
  fun al d n m k j0 f t {
    if k < n {
      let hi = cell_index m n m; let c = k + 1u64; let s = row_start m c;
      use zero_leq64 k; use zero_leq64 n; use leq_refl64 n; use row_zero n m {};
      use split_rows n m 0u64 k n {} {} {} {}; use next_index k n {}; use lt_leq 0u64 s {};
      use bounds_left t 0u64 hi {} s {} al; use bounds_right t 0u64 hi {} s {} al;
      let l = part_left t s al; let r = part_right t s al;
      let r = par_rows al (sized d) n m {} j0 f c n {} {} r;
      use bounds_join l r 0u64 s hi {} {} {} {};
      let r = part_join l r 0u64 s hi {} {} {};
      use bounds_array r 0u64 hi {};
      part_array r 0u64 hi {}
    } else { t }
  }

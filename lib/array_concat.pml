// Concatenation and extraction: a new array is filled by copies of regions.
include lib.bool
include lib.nat
include lib.nat_proofs
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.array
include lib.array_region
include lib.array_blit

// A whole array which is not empty.
val fits_all : ∀lo hi∈uint64, lo ≤ hi ⇒ fits⟨lo,lo,hi - lo,hi⟩ =
  fun lo hi h { use sub_add hi lo; use add_comm (hi - lo) lo; use leq_refl64 lo; use leq_refl64 hi; qed }

val zero_leq64 : ∀x∈uint64, 0u64 ≤ x =
  fun x { use to_nat_zero; use leq_nat 0u64 x; use zero_leq (to_nat x); qed }

//// Extraction //////////////////////////////////////////////////////////////

// The [d + 1] elements from the index [p]. The first index of the result is 0.
val region : ∀a, ∀t∈array⟨uint64,a⟩, ∀p d∈uint64, fits⟨array_min t,p,d,array_max t⟩ ⇒
    array⟨uint64,a⟩ =
  fun t p d h {
    let a such that t : array⟨uint64,a⟩;
    let r0 = array_new t 0u64 d;
    use zero_leq64 d; use min_new t 0u64 d {}; use max_new t 0u64 d {};
    use add_zero d; use add_comm d 0u64; use leq_refl64 d; use leq_refl64 0u64;
    let n = to_nat d;
    let r = blit r0 t n d p 0u64 {} {} {};
    use blit_bounds r0 t n d p 0u64 {} {} {};
    let lo = array_min r; let hi = array_max r;
    use eq_equal lo 0u64 {}; use eq_equal hi d {};
    let g : filled⟨a,r⟩ = fun k {
      use inside_law r k; use zero_leq64 k;
      use blit_get r0 t n d p 0u64 {} {} {} k {} {};
      use add_zero k; use add_sub k 0u64;
      use add_comm p d; use add_sub d p;
      use shift_leq p (p + d) k {} {};
      let i = p + k;
      use leq_trans64 (array_min t) p i {} {}; use leq_trans64 i (p + d) (array_max t) {} {};
      use inside_law t i;
      array_get t i
    };
    array_filled r {} g
  }

// The elements with an index between [i] and [j], if they exist.
val array_sub : ∀a, array⟨uint64,a⟩ ⇒ uint64 ⇒ uint64 ⇒ array⟨uint64,a⟩ = fun t i j {
  let first = array_min t; let last = array_max t;
  let lo : uint64 = if first ≤ i { i } else { first };
  let hi : uint64 = if j ≤ last { j } else { last };
  if lo ≤ hi { if first ≤ lo && hi ≤ last {
    let d = hi - lo;
    use fits_all lo hi {}; use leq_trans64 (lo + d) hi last {} {};
    region t lo d {}
  } else { [||] } } else { [||] }
}

//// Concatenation ///////////////////////////////////////////////////////////

// The first index of the second array is [q], and [e] is the last one of the result.
val append : ∀a, ∀t u∈array⟨uint64,a⟩, ∀q d e∈uint64,
    array_min t ≤ array_max t ⇒ q ≡ array_max t + 1u64 ⇒ array_max t < q ⇒
    fits⟨array_min u,array_min u,d,array_max u⟩ ⇒ e ≡ q + d ⇒ q ≤ e ⇒ array⟨uint64,a⟩ =
  fun t u q d e h1 h2 h3 h4 h5 h6 {
    let a such that t : array⟨uint64,a⟩;
    let lo = array_min t; let last = array_max t; let p = array_min u;
    use fits_all lo last {}; let c = last - lo; use sub_add last lo; use add_comm c lo;
    use lt_leq last q {}; use leq_trans64 lo last q {} {};
    use leq_trans64 last q e {} {}; use leq_trans64 lo last e {} {}; use leq_refl64 e;
    let r0 = array_new t lo e; use min_new t lo e {}; use max_new t lo e {};
    let m = to_nat c;
    let r1 = blit r0 t m c lo lo {} {} {};
    use blit_bounds r0 t m c lo lo {} {} {};
    let lo1 = array_min r1; let hi1 = array_max r1;
    use eq_equal lo1 lo {}; use eq_equal hi1 e {};
    let n = to_nat d;
    let r = blit r1 u n d p q {} {} {};
    use blit_bounds r1 u n d p q {} {} {};
    let lo2 = array_min r; let hi2 = array_max r;
    use eq_equal lo2 lo {}; use eq_equal hi2 e {};
    let g : filled⟨a,r⟩ = fun k {
      use inside_law r k; use inside_law r1 k;
      if k ≤ last {
        use leq_lt_trans64 k last q {} {}; use lt_not_leq64 k q {};
        use blit_other r1 u n d p q {} {} {} k {};
        use blit_get r0 t m c lo lo {} {} {} k {} {};
        use sub_add k lo; use add_comm lo (k - lo);
        use inside_law t k;
        array_get t k
      } else {
        use not_leq_lt last k {}; use next_index last k {};
        use blit_get r1 u n d p q {} {} {} k {} {};
        use distance_leq q d k {} {};
        let j = k - q;
        use add_comm p d; use add_sub d p;
        use shift_leq p (p + d) j {} {};
        use leq_trans64 (p + j) (p + d) (array_max u) {} {};
        use inside_law u (p + j);
        array_get u (p + j)
      }
    };
    array_filled r {} g
  }

// The elements of [t] keep their indexes, and the ones of [u] are after them. If there are
// more elements than indexes, the result is [t].
val array_concat : ∀a, array⟨uint64,a⟩ ⇒ array⟨uint64,a⟩ ⇒ array⟨uint64,a⟩ = fun t u {
  let last = array_max t; let p = array_min u; let hi = array_max u;
  if array_min t ≤ last {
    if p ≤ hi {
      let q = last + 1u64; let d = hi - p; let e = q + d;
      use fits_all p hi {};
      if last < q { if q ≤ e { append t u q d e {} {} {} {} {} {} } else { t } } else { t }
    } else { t }
  } else { u }
}

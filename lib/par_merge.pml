// Parallel merge of two arrays: each task fills a part of the result.
include lib.bool
include lib.nat
include lib.nat_proofs
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.array
include lib.array_region
include lib.array_blit
include lib.array_concat
include lib.array_split
include lib.merge_arrays

//// Sequential merge: bounds ////////////////////////////////////////////////

open merge_from
val rec merge_bounds : ∀a, ∀cmp∈(a ⇒ a ⇒ bool), ∀s∈array⟨uint64,a⟩, ∀hs∈(inside s (array_min s)),
    ∀t∈array⟨uint64,a⟩, ∀r∈array⟨uint64,any⟩, ∀n∈nat, ∀d k i j∈uint64,
    ∀hn∈(n ≡ to_nat d), ∀h∈fits⟨array_min r,k,d,array_max r⟩,
    (array_min (merge_from cmp s hs t r n d k i j hn h) =? array_min r &&
     array_max (merge_from cmp s hs t r n d k i j hn h) =? array_max r) =
  fun cmp s hs t r n d k i j hn h {
    let a such that s : array⟨uint64,a⟩;
    use fits_first r k d {};
    let b = first_is cmp s t i j;
    let x = element s hs t b i j;
    use min_set r k x; use max_set r k x;
    let r' = array_update r k x;
    use eq_refl64 (array_min r); use eq_refl64 (array_max r);
    if d =? 0u64 { qed } else {
      use dec64 d {}; let l = to_nat (d - 1u64);
      case n {
        Zero → ✂
        S[m] →
          use fits_next (array_min r) k d (array_max r) {} {};
          let i' = if b { i + 1u64 } else { i };
          let j' = if b { j } else { j + 1u64 };
          use merge_bounds cmp s hs t r' m (d - 1u64) (k + 1u64) i' j' {} {}; qed
      }
    }
  }

close merge_from merge_bounds

//// Fill a whole array //////////////////////////////////////////////////////

// The elements of the array [r], which is not empty.
val fill : ∀a, (a ⇒ a ⇒ bool) ⇒ ∀s∈array⟨uint64,a⟩, inside s (array_min s) ⇒
    array⟨uint64,a⟩ ⇒ ∀r∈array⟨uint64,any⟩, array_min r ≤ array_max r ⇒ uint64 ⇒ uint64 ⇒
    array⟨uint64,any⟩ =
  fun cmp s hs t r h i j {
    let lo = array_min r; let hi = array_max r; let d = hi - lo;
    use fits_all lo hi {}; let n = to_nat d;
    let h1 : n ≡ to_nat d = {}; let h2 : fits⟨array_min r,lo,d,array_max r⟩ = {};
    merge_from cmp s hs t r n d lo i j h1 h2
  }
type same⟨r:τ,u:τ⟩ = (array_min r =? array_min u && array_max r =? array_max u) ≡ true
val fill_bounds : ∀a, ∀cmp∈(a ⇒ a ⇒ bool), ∀s∈array⟨uint64,a⟩, ∀hs∈(inside s (array_min s)),
    ∀t∈array⟨uint64,a⟩, ∀r∈array⟨uint64,any⟩, ∀h∈(array_min r ≤ array_max r), ∀i j∈uint64,
    same⟨fill cmp s hs t r h i j,r⟩ =
  fun cmp s hs t r h i j {
    let lo = array_min r; let hi = array_max r; let d = hi - lo;
    use fits_all lo hi {}; let n = to_nat d;
    let h1 : n ≡ to_nat d = {}; let h2 : fits⟨array_min r,lo,d,array_max r⟩ = {};
    use merge_bounds cmp s hs t r n d lo i j h1 h2; qed
  }
// All the elements are written if the merge starts from the first one.
val merge_all : ∀a, ∀cmp∈(a ⇒ a ⇒ bool), ∀s∈array⟨uint64,a⟩, ∀hs∈(inside s (array_min s)),
    ∀t∈array⟨uint64,a⟩, ∀r∈array⟨uint64,any⟩, ∀n∈nat, ∀d lo i j∈uint64,
    ∀hn∈(n ≡ to_nat d), ∀h∈fits⟨array_min r,lo,d,array_max r⟩, lo ≡ array_min r ⇒
    lo + d ≡ array_max r ⇒ filled⟨a,merge_from cmp s hs t r n d lo i j hn h⟩ =
  fun cmp s hs t r n d lo i j hn h e1 e2 {
    let a such that s : array⟨uint64,a⟩;
    let g : before⟨a,r,lo⟩ = fun q hq { use inside_law r q; ✂ };
    merge_filled cmp s hs t r n d lo i j hn h e2 g
  }
val fill_filled : ∀a, ∀cmp∈(a ⇒ a ⇒ bool), ∀s∈array⟨uint64,a⟩, ∀hs∈(inside s (array_min s)),
    ∀t∈array⟨uint64,a⟩, ∀r∈array⟨uint64,any⟩, ∀h∈(array_min r ≤ array_max r), ∀i j∈uint64,
    filled⟨a,fill cmp s hs t r h i j⟩ =
  fun cmp s hs t r h i j {
    let lo = array_min r; let hi = array_max r; let d = hi - lo;
    use fits_all lo hi {}; let n = to_nat d; use sub_add hi lo; use add_comm d lo;
    let h1 : n ≡ to_nat d = {}; let h2 : fits⟨array_min r,lo,d,array_max r⟩ = {};
    let h3 : lo + d ≡ array_max r = {};
    merge_all cmp s hs t r n d lo i j h1 h2 {} h3
  }

close fill fill_bounds merge_all fill_filled

//// Two parts ///////////////////////////////////////////////////////////////

// Does the element [p] of [s] come before the element [q] of [t]?
val comes_first : ∀a, (a ⇒ a ⇒ bool) ⇒ array⟨uint64,a⟩ ⇒ array⟨uint64,a⟩ ⇒ uint64 ⇒ uint64 ⇒
    bool =
  fun cmp s t p q {
    if inside s p { if inside t q { cmp (array_get s p) (array_get t q) } else { true } }
    else { false } }

// How many elements of [s] are among the [c] first ones of the result, for a merge that
// starts at [i] and [j]? This is between [lo] and [hi]. We do not prove it: the arrays
// would only be badly sorted.
val rec cut : ∀a, nat ⇒ (a ⇒ a ⇒ bool) ⇒ array⟨uint64,a⟩ ⇒ array⟨uint64,a⟩ ⇒ uint64 ⇒ uint64 ⇒
    uint64 ⇒ uint64 =
  fun n cmp s t k lo hi {
    case n {
      Zero → lo
      S[n] →
        if lo < hi {
          let p = lo + (hi - lo) / 2u64;
          if comes_first cmp s t p (k - p - 1u64) { cut n cmp s t k (p + 1u64) hi }
          else { cut n cmp s t k lo p }
        } else { lo }
    }
  }

type middle⟨lo:τ,q:τ,hi:τ⟩ = ((lo ≤ q && q < q + 1u64) && q + 1u64 ≤ hi) ≡ true

// The two parts of [r] are not empty.
val left_part : ∀r∈array⟨uint64,any⟩, ∀q∈uint64, middle⟨array_min r,q,array_max r⟩ ⇒
    (array_min (array_left r (q + 1u64)) ≤ array_max (array_left r (q + 1u64))) =
  fun r q h {
    let m = q + 1u64; let lo = array_min r;
    use leq_lt_trans64 lo q m {} {}; use min_left r m {}; use max_left r m {};
    use add_sub q 1u64; qed }
val right_part : ∀r∈array⟨uint64,any⟩, ∀q∈uint64, middle⟨array_min r,q,array_max r⟩ ⇒
    (array_min (array_right r (q + 1u64)) ≤ array_max (array_right r (q + 1u64))) =
  fun r q h {
    let m = q + 1u64; let lo = array_min r;
    use leq_lt_trans64 lo q m {} {}; use min_right r m {}; use max_right r m {}; qed }

// Two arrays with the same bounds as these parts.
val parts_adjacent : ∀r∈array⟨uint64,any⟩, ∀q∈uint64, middle⟨array_min r,q,array_max r⟩ ⇒
    ∀t u∈array⟨uint64,any⟩, same⟨t,array_left r (q + 1u64)⟩ ⇒ same⟨u,array_right r (q + 1u64)⟩ ⇒
    adjacent⟨t,u⟩ =
  fun r q h t u h1 h2 {
    let m = q + 1u64; let lo = array_min r;
    use leq_lt_trans64 lo q m {} {}; use add_sub q 1u64;
    use min_left r m {}; use max_left r m {}; use min_right r m {}; use max_right r m {};
    let a = array_min t; let b = array_max t; let c = array_min u; let d = array_max u;
    let l = array_left r m; let v = array_right r m;
    let a' = array_min l; let b' = array_max l; let c' = array_min v; let d' = array_max v;
    use eq_equal a a' {}; use eq_equal b b' {}; use eq_equal c c' {}; use eq_equal d d' {};
    use eq_refl64 m; qed }

//// Parallel merge //////////////////////////////////////////////////////////

// Fill [r] with at most 2^n tasks.
val rec par_fill : ∀a, nat ⇒ (a ⇒ a ⇒ bool) ⇒ ∀s∈array⟨uint64,a⟩, inside s (array_min s) ⇒
    array⟨uint64,a⟩ ⇒ ∀r∈array⟨uint64,any⟩, array_min r ≤ array_max r ⇒ uint64 ⇒ uint64 ⇒
    array⟨uint64,any⟩ =
  fun n cmp s hs t r h i j {
    case n {
      Zero → fill cmp s hs t r h i j
      S[n] →
        let lo = array_min r; let hi = array_max r;
        let q = lo + (hi - lo) / 2u64;
        if (lo ≤ q && q < q + 1u64) && q + 1u64 ≤ hi {
          use left_part r q {}; use right_part r q {};
          let m = q + 1u64; let l = array_left r m; let u = array_right r m;
          let a = parallel { par_fill n cmp s hs t l {} i j };
          let c = m - lo; let k = (i + j) + c;
          let last = array_max t + 1u64; let end_ = array_max s + 1u64;
          let first : uint64 = if k ≤ i + last { i } else { k - last };
          let p = cut 64 cmp s t k first (if i + c ≤ end_ { i + c } else { end_ });
          let b = par_fill n cmp s hs t u {} p (k - p);
          array_join (force a) b
        } else { fill cmp s hs t r h i j }
    }
  }

val rec par_bounds : ∀a, ∀n∈nat, ∀cmp∈(a ⇒ a ⇒ bool), ∀s∈array⟨uint64,a⟩,
    ∀hs∈(inside s (array_min s)), ∀t∈array⟨uint64,a⟩, ∀r∈array⟨uint64,any⟩,
    ∀h∈(array_min r ≤ array_max r), ∀i j∈uint64, same⟨par_fill n cmp s hs t r h i j,r⟩ =
  fun n cmp s hs t r h i j {
    let a such that s : array⟨uint64,a⟩;
    case n {
      Zero → use fill_bounds cmp s hs t r h i j; qed
      S[n] →
        let lo = array_min r; let hi = array_max r;
        let q = lo + (hi - lo) / 2u64;
        if (lo ≤ q && q < q + 1u64) && q + 1u64 ≤ hi {
          use left_part r q {}; use right_part r q {};
          let m = q + 1u64; let l = array_left r m; let u = array_right r m;
          let v = par_fill n cmp s hs t l {} i j;
          use par_bounds n cmp s hs t l {} i j;
          let c = m - lo; let k = (i + j) + c;
          let last = array_max t + 1u64; let end_ = array_max s + 1u64;
          let first : uint64 = if k ≤ i + last { i } else { k - last };
          let p = cut 64 cmp s t k first (if i + c ≤ end_ { i + c } else { end_ });
          let w = par_fill n cmp s hs t u {} p (k - p);
          use par_bounds n cmp s hs t u {} p (k - p);
          use parts_adjacent r q {} v w {} {};
          use min_join v w {}; use max_join v w {};
          use leq_lt_trans64 lo q m {} {}; use min_left r m {}; use max_right r m {};
          qed
        } else { use fill_bounds cmp s hs t r h i j; qed }
    }
  }

val rec par_filled : ∀a, ∀n∈nat, ∀cmp∈(a ⇒ a ⇒ bool), ∀s∈array⟨uint64,a⟩,
    ∀hs∈(inside s (array_min s)), ∀t∈array⟨uint64,a⟩, ∀r∈array⟨uint64,any⟩,
    ∀h∈(array_min r ≤ array_max r), ∀i j∈uint64, filled⟨a,par_fill n cmp s hs t r h i j⟩ =
  fun n cmp s hs t r h i j {
    let a such that s : array⟨uint64,a⟩;
    case n {
      Zero → fill_filled cmp s hs t r h i j
      S[n] →
        let lo = array_min r; let hi = array_max r;
        let q = lo + (hi - lo) / 2u64;
        if (lo ≤ q && q < q + 1u64) && q + 1u64 ≤ hi {
          use left_part r q {}; use right_part r q {};
          let m = q + 1u64; let l = array_left r m; let u = array_right r m;
          let v = par_fill n cmp s hs t l {} i j;
          use par_bounds n cmp s hs t l {} i j;
          let c = m - lo; let k = (i + j) + c;
          let last = array_max t + 1u64; let end_ = array_max s + 1u64;
          let first : uint64 = if k ≤ i + last { i } else { k - last };
          let p = cut 64 cmp s t k first (if i + c ≤ end_ { i + c } else { end_ });
          let w = par_fill n cmp s hs t u {} p (k - p);
          use par_bounds n cmp s hs t u {} p (k - p);
          use parts_adjacent r q {} v w {} {};
          let g : filled⟨a,v⟩ = par_filled n cmp s hs t l {} i j;
          let g' : filled⟨a,w⟩ = par_filled n cmp s hs t u {} p (k - p);
          fun e {
            use inside_join v w {} e;
            if inside v e { use get_join_left v w {} e; g e }
            else { use get_join_right v w {} e; g' e }
          }
        } else { fill_filled cmp s hs t r h i j }
    }
  }
close par_fill par_bounds par_filled

// The same as [merge], with at most 2^n tasks.
val par_merge : ∀a, nat ⇒ (a ⇒ a ⇒ bool) ⇒ array⟨uint64,a⟩ ⇒ array⟨uint64,a⟩ ⇒
    array⟨uint64,a⟩ =
  fun n cmp s t {
    let a such that s : array⟨uint64,a⟩;
    let i = array_min s; let j = array_min t;
    if inside s i { if inside t j {
      let d = ((array_max s - i) + (array_max t - j)) + 1u64;
      let r0 = array_new s 0u64 d;
      use zero_leq64 d; use min_new s 0u64 d {}; use max_new s 0u64 d {};
      let r = par_fill n cmp s {} t r0 {} i j;
      use par_bounds n cmp s {} t r0 {} i j;
      let lo = array_min r; let hi = array_max r;
      use eq_equal lo 0u64 {}; use eq_equal hi d {};
      let g : filled⟨a,r⟩ = par_filled n cmp s {} t r0 {} i j;
      array_filled r {} g
    } else { s } } else { t }
  }

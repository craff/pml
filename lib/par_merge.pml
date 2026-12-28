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
include lib.array_part
include lib.merge_arrays

//// Sequential merge ////////////////////////////////////////////////////////

open merge_from

// The elements of [r], which is not empty.
val fill : ∀a, (a ⇒ a ⇒ bool) ⇒ ∀s∈array⟨uint64,a⟩, inside s (array_min s) ⇒
    array⟨uint64,a⟩ ⇒ ∀lo hi∈uint64, between_part⟨any,lo,hi⟩ ⇒ lo ≤ hi ⇒ uint64 ⇒ uint64 ⇒
    between_part⟨any,lo,hi⟩ =
  fun cmp s hs t lo hi r h i j {
    let d = hi - lo; use fits_all lo hi {}; let n = to_nat d;
    let h1 : n ≡ to_nat d = {}; let h2 : fits⟨lo,lo,d,hi⟩ = {};
    merge_from cmp s hs t lo hi r n d lo i j h1 h2
  }
// All the elements are written if the merge starts from the first one.
val merge_all : ∀a, ∀cmp∈(a ⇒ a ⇒ bool), ∀s∈array⟨uint64,a⟩, ∀hs∈(inside s (array_min s)),
    ∀t∈array⟨uint64,a⟩, ∀lo hi∈uint64, ∀r∈between_part⟨any,lo,hi⟩, ∀n∈nat, ∀d i j∈uint64,
    ∀hn∈(n ≡ to_nat d), ∀h∈fits⟨lo,lo,d,hi⟩, lo + d ≡ hi ⇒
    filled⟨a,merge_from cmp s hs t lo hi r n d lo i j hn h⟩ =
  fun cmp s hs t lo hi r n d i j hn h e {
    let a such that s : array⟨uint64,a⟩;
    let g : before⟨a,r,lo⟩ = fun q hq { use inside_law r q; ✂ };
    merge_filled cmp s hs t lo hi r n d lo i j hn h e g
  }
val fill_filled : ∀a, ∀cmp∈(a ⇒ a ⇒ bool), ∀s∈array⟨uint64,a⟩, ∀hs∈(inside s (array_min s)),
    ∀t∈array⟨uint64,a⟩, ∀lo hi∈uint64, ∀r∈between_part⟨any,lo,hi⟩, ∀h∈(lo ≤ hi), ∀i j∈uint64,
    filled⟨a,fill cmp s hs t lo hi r h i j⟩ =
  fun cmp s hs t lo hi r h i j {
    let d = hi - lo; use fits_all lo hi {}; let n = to_nat d;
    use sub_add hi lo; use add_comm d lo;
    let h1 : n ≡ to_nat d = {}; let h2 : fits⟨lo,lo,d,hi⟩ = {}; let h3 : lo + d ≡ hi = {};
    merge_all cmp s hs t lo hi r n d i j h1 h2 h3
  }

close merge_from fill merge_all fill_filled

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

// Can we cut between [lo] and [hi] before the index [m]? We do not know the type of the
// elements, so the distance must be a multiple of 8.
val good_cut : uint64 ⇒ uint64 ⇒ uint64 ⇒ bool = fun lo m hi {
  (lo < m && m ≤ hi) && (m - lo) % 8u64 =? 0u64 }

type cut_facts⟨lo:τ,m:τ,hi:τ⟩ = (((({} | (lo < m) ≡ true) | (m ≤ hi) ≡ true) | (lo ≤ m) ≡ true)
  | (lo ≤ m - 1u64) ≡ true) | ((m - lo) % 8u64 =? 0u64) ≡ true
val rec lt_succ_leq : ∀m n∈nat, m <ₙ S[n] ⇒ m ≤ₙ n = fun m n h {
  case m { Zero → use zero_leq n; qed
         | S[p] → case n { Zero → case p { Zero → ✂ | S[_] → ✂ }
                         | S[q] → use lt_succ_leq p q {}; qed } }
}
val lt_leq_pred : ∀lo m∈uint64, lo < m ⇒ lo ≤ m - 1u64 =
  fun lo m h {
    use lt_pos lo m {}; use to_nat_succ m {}; use lt_nat lo m; use leq_nat lo (m - 1u64);
    use lt_succ_leq (to_nat lo) (to_nat (m - 1u64)) {}; qed }
val not_before : ∀m k∈uint64, (k ≤ m - 1u64) ≡ false ⇒ m ≤ k = fun m k h {
  let l = m - 1u64;
  if m ≤ k { qed } else { use not_leq_lt k m {}; use lt_leq_pred k m {}; ✂ } }
val good_cut_facts : ∀lo m hi∈uint64, good_cut lo m hi ⇒ cut_facts⟨lo,m,hi⟩ = fun lo m hi h {
  use lt_leq lo m {}; use lt_leq_pred lo m {}; qed }

//// Parallel merge //////////////////////////////////////////////////////////

// Fill [r] with at most 2^n tasks.
val rec par_fill : ∀a, nat ⇒ (a ⇒ a ⇒ bool) ⇒ ∀s∈array⟨uint64,a⟩, inside s (array_min s) ⇒
    array⟨uint64,a⟩ ⇒ ∀lo hi∈uint64, between_part⟨any,lo,hi⟩ ⇒ lo ≤ hi ⇒ uint64 ⇒ uint64 ⇒
    between_part⟨any,lo,hi⟩ =
  fun n cmp s hs t lo hi r h i j {
    case n {
      Zero → fill cmp s hs t lo hi r h i j
      S[n] →
        let m = lo + (hi - lo) / 16u64 * 8u64;
        if good_cut lo m hi {
          use good_cut_facts lo m hi {};
          let e : aligned⟨any,m - array_min r⟩ = Any[{}];
          use bounds_left r lo hi {} m {} e; use bounds_right r lo hi {} m {} e;
          let l = part_left r m e; let u = part_right r m e;
          let a = parallel { par_fill n cmp s hs t lo (m - 1u64) l {} i j };
          let c = m - lo; let k = (i + j) + c;
          let last = array_max t + 1u64; let end_ = array_max s + 1u64;
          let first : uint64 = if k ≤ i + last { i } else { k - last };
          let p = cut 64 cmp s t k first (if i + c ≤ end_ { i + c } else { end_ });
          let b = par_fill n cmp s hs t m hi u {} p (k - p);
          let a = force a;
          use bounds_join a b lo m hi {} {} {} {};
          part_join a b lo m hi {} {} {}
        } else { fill cmp s hs t lo hi r h i j }
    }
  }

// Two filled parts.
val join_filled : ∀a, ∀t u∈part⟨any⟩, ∀lo m hi∈uint64, ∀h1∈bounds⟨t,lo,m - 1u64⟩,
    ∀h2∈bounds⟨u,m,hi⟩, ∀h3∈(lo ≤ m), cut_facts⟨lo,m,hi⟩ ⇒ filled⟨a,t⟩ ⇒ filled⟨a,u⟩ ⇒
    filled⟨a,part_join t u lo m hi h1 h2 h3⟩ =
  fun t u lo m hi h1 h2 h3 c g g' k {
    let r = part_join t u lo m hi h1 h2 h3;
    use bounds_join t u lo m hi h1 h2 h3 {};
    use inside_law r k; use inside_law t k; use inside_law u k;
    if k ≤ m - 1u64 {
      if lo ≤ k { use get_join_left t u lo m hi h1 h2 h3 k; g k } else { ✂ }
    } else {
      use not_before m k {};
      if lo ≤ k { use get_join_right t u lo m hi h1 h2 h3 k; g' k } else { ✂ }
    }
  }

val rec par_filled : ∀a, ∀n∈nat, ∀cmp∈(a ⇒ a ⇒ bool), ∀s∈array⟨uint64,a⟩,
    ∀hs∈(inside s (array_min s)), ∀t∈array⟨uint64,a⟩, ∀lo hi∈uint64,
    ∀r∈between_part⟨any,lo,hi⟩, ∀h∈(lo ≤ hi), ∀i j∈uint64,
    filled⟨a,par_fill n cmp s hs t lo hi r h i j⟩ =
  fun n cmp s hs t lo hi r h i j {
    let a such that s : array⟨uint64,a⟩;
    case n {
      Zero → fill_filled cmp s hs t lo hi r h i j
      S[n] →
        let m = lo + (hi - lo) / 16u64 * 8u64;
        if good_cut lo m hi {
          use good_cut_facts lo m hi {};
          let e : aligned⟨any,m - array_min r⟩ = Any[{}];
          use bounds_left r lo hi {} m {} e; use bounds_right r lo hi {} m {} e;
          let l = part_left r m e; let u = part_right r m e;
          let v = par_fill n cmp s hs t lo (m - 1u64) l {} i j;
          let c = m - lo; let k = (i + j) + c;
          let last = array_max t + 1u64; let end_ = array_max s + 1u64;
          let first : uint64 = if k ≤ i + last { i } else { k - last };
          let p = cut 64 cmp s t k first (if i + c ≤ end_ { i + c } else { end_ });
          let w = par_fill n cmp s hs t m hi u {} p (k - p);
          let g : filled⟨a,v⟩ = par_filled n cmp s hs t lo (m - 1u64) l {} i j;
          let g' : filled⟨a,w⟩ = par_filled n cmp s hs t m hi u {} p (k - p);
          join_filled v w lo m hi {} {} {} {} g g'
        } else { fill_filled cmp s hs t lo hi r h i j }
    }
  }
close par_fill par_filled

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
      let r = par_fill n cmp s {} t 0u64 d r0 {} i j;
      let g : filled⟨a,r⟩ = par_filled n cmp s {} t 0u64 d r0 {} i j;
      array_of_part r 0u64 d {} {} g
    } else { s } } else { t }
  }

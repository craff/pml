// Copy of regions between two arrays. A region has [d + 1] elements
// from the index [p].
include lib.bool
include lib.nat
include lib.nat_proofs
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.array
include lib.array_region

//// Regions between two bounds //////////////////////////////////////////////

type fits⟨lo:τ,p:τ,d:τ,hi:τ⟩ = ((lo ≤ p && p ≤ p + d) && p + d ≤ hi) ≡ true

val fits_first : ∀a, ∀t∈array⟨uint64,a⟩, ∀p d∈uint64,
    fits⟨array_min t,p,d,array_max t⟩ ⇒ inside t p =
  fun t p d h { use leq_trans64 p (p + d) (array_max t) {} {}; use inside_law t p; qed }

val not_zero : ∀d∈uint64, (d =? 0u64) ≡ false ⇒ 1u64 ≤ d =
  fun d h {
    use to_nat_zero; use to_nat_one; use eq_nat d 0u64; use leq_nat 1u64 d;
    case to_nat d { Zero → ✂ | S[n] → use zero_leq n; qed } }

val fits_next : ∀lo p d hi∈uint64, (d =? 0u64) ≡ false ⇒ fits⟨lo,p,d,hi⟩ ⇒
    fits⟨lo,p + 1u64,d - 1u64,hi⟩ =
  fun lo p d hi h1 h2 {
    use not_zero d {}; use add_comm p d; use add_sub d p; let e = p + d;
    use shift_leq p e 1u64 {} {}; use leq_trans64 lo p (p + 1u64) {} {};
    use add_sub_assoc p 1u64 d; qed }

//// Copy ////////////////////////////////////////////////////////////////////

// The unary integer [n] is equal to [d], and is only for the termination.
val rec blit : ∀a, ∀r t∈array⟨uint64,a⟩, ∀n∈nat, ∀d p q∈uint64,
    n ≡ to_nat d ⇒ fits⟨array_min t,p,d,array_max t⟩ ⇒
    fits⟨array_min r,q,d,array_max r⟩ ⇒ array⟨uint64,a⟩ =
  fun r t n d p q hn h1 h2 {
    use fits_first t p d {}; use fits_first r q d {};
    let x = array_get t p;
    use min_set r q x; use max_set r q x;
    let r' = array_update r q x;
    if d =? 0u64 { r' } else {
      use dec64 d {}; let l = to_nat (d - 1u64);
      case n {
        Zero → ✂
        S[m] →
          use fits_next (array_min t) p d (array_max t) {} {};
          use fits_next (array_min r) q d (array_max r) {} {};
          blit r' t m (d - 1u64) (p + 1u64) (q + 1u64) {} {} {}
      }
    }
  }

//// Laws ////////////////////////////////////////////////////////////////////

val rec blit_bounds : ∀a, ∀r t∈array⟨uint64,a⟩, ∀n∈nat, ∀d p q∈uint64,
    ∀hn∈(n ≡ to_nat d), ∀h1∈fits⟨array_min t,p,d,array_max t⟩,
    ∀h2∈fits⟨array_min r,q,d,array_max r⟩,
    (array_min (blit r t n d p q hn h1 h2) =? array_min r &&
     array_max (blit r t n d p q hn h1 h2) =? array_max r) =
  fun r t n d p q hn h1 h2 {
    use fits_first t p d {}; use fits_first r q d {};
    let x = array_get t p;
    use min_set r q x; use max_set r q x; use inside_set r q x q;
    let r' = array_update r q x;
    use eq_refl64 (array_min r); use eq_refl64 (array_max r);
    if d =? 0u64 { qed } else {
      use dec64 d {}; let l = to_nat (d - 1u64);
      case n {
        Zero → ✂
        S[m] →
          use fits_next (array_min t) p d (array_max t) {} {};
          use fits_next (array_min r) q d (array_max r) {} {};
          use blit_bounds r' t m (d - 1u64) (p + 1u64) (q + 1u64) {} {} {}; qed
      }
    }
  }

val outside : ∀q d k∈uint64, q ≤ q + d ⇒ (q ≤ k && k ≤ q + d) ≡ false ⇒ q ≡ k ⇒ ∀b, b =
  fun q d k h1 h2 e { use leq_refl64 k; ✂ }

// The other elements do not change.
val rec blit_other : ∀a, ∀r t∈array⟨uint64,a⟩, ∀n∈nat, ∀d p q∈uint64,
    ∀hn∈(n ≡ to_nat d), ∀h1∈fits⟨array_min t,p,d,array_max t⟩,
    ∀h2∈fits⟨array_min r,q,d,array_max r⟩, ∀k∈index⟨uint64,r⟩,
    (q ≤ k && k ≤ q + d) ≡ false ⇒
    array_get (blit r t n d p q hn h1 h2) k ≡ array_get r k =
  fun r t n d p q hn h1 h2 k h {
    use fits_first t p d {}; use fits_first r q d {};
    let x = array_get t p;
    use min_set r q x; use max_set r q x; use inside_set r q x k;
    let r' = array_update r q x;
    use get_set_other r q x k (outside q d k {} {});
    if d =? 0u64 { qed } else {
      use dec64 d {}; let l = to_nat (d - 1u64);
      case n {
        Zero → ✂
        S[m] →
          use fits_next (array_min t) p d (array_max t) {} {};
          use fits_next (array_min r) q d (array_max r) {} {};
          use not_zero d {}; use add_comm q d; use add_sub d q; let e = q + d;
          use shift_leq q e 1u64 {} {}; use add_sub_assoc q 1u64 d;
          if q + 1u64 ≤ k {
            use leq_trans64 q (q + 1u64) k {} {};
            use blit_other r' t m (d - 1u64) (p + 1u64) (q + 1u64) {} {} {} k {}; qed
          } else {
            use blit_other r' t m (d - 1u64) (p + 1u64) (q + 1u64) {} {} {} k {}; qed }
      }
    }
  }

val sub_next : ∀k q∈uint64, k - (q + 1u64) ≡ (k - q) - 1u64 =
  fun k q {
    let y = k - q; let z = y - 1u64;
    use sub_add y 1u64; use sub_add k q;
    use add_comm q 1u64; use add_assoc z 1u64 q;
    use add_sub z (q + 1u64); qed }

val rec blit_get : ∀a, ∀r t∈array⟨uint64,a⟩, ∀n∈nat, ∀d p q∈uint64,
    ∀hn∈(n ≡ to_nat d), ∀h1∈fits⟨array_min t,p,d,array_max t⟩,
    ∀h2∈fits⟨array_min r,q,d,array_max r⟩, ∀k∈uint64, q ≤ k ⇒ k ≤ q + d ⇒
    array_get (blit r t n d p q hn h1 h2) k ≡ array_get t (p + (k - q)) =
  fun r t n d p q hn h1 h2 k k1 k2 {
    use fits_first t p d {}; use fits_first r q d {};
    let x = array_get t p;
    use min_set r q x; use max_set r q x; use inside_set r q x q; use get_set_same r q x;
    let r' = array_update r q x;
    use sub_self q; use add_zero p; use add_zero q;
    if d =? 0u64 {
      use eq_equal d 0u64 {}; use leq_anti64 q k {} {}; qed
    } else {
      use dec64 d {}; let l = to_nat (d - 1u64);
      case n {
        Zero → ✂
        S[m] →
          use fits_next (array_min t) p d (array_max t) {} {};
          use fits_next (array_min r) q d (array_max r) {} {};
          use not_zero d {}; use add_comm q d; use add_sub d q; let e = q + d;
          use shift_leq q e 1u64 {} {}; use add_sub_assoc q 1u64 d;
          if q < k {
            use next_index q k {}; use sub_next k q; use add_sub_assoc p 1u64 (k - q);
            use blit_get r' t m (d - 1u64) (p + 1u64) (q + 1u64) {} {} {} k {} {}; qed
          } else {
            use leq_not_lt q k {} {};
            let e = q + 1u64;
            if e ≤ q { use leq_anti64 q e {} {}; use add_comm q 1u64; use add_sub 1u64 q; ✂ } else {
            use blit_other r' t m (d - 1u64) (p + 1u64) (q + 1u64) {} {} {} q {}; qed }
          }
      }
    }
  }

//// In an existing array ////////////////////////////////////////////////////

// Copy [d + 1] elements of [t], from the index [p], to the indexes of [r] that start at
// [q]. The result is [r], in place, and it does not change if a region is not in its array.
val array_blit : ∀a, array⟨uint64,a⟩ ⇒ uint64 ⇒ array⟨uint64,a⟩ ⇒ uint64 ⇒ uint64 ⇒
    array⟨uint64,a⟩ =
  fun t p r q d {
    let e = p + d; let f = q + d;
    if array_min t ≤ p && (p ≤ e && e ≤ array_max t) {
      if array_min r ≤ q && (q ≤ f && f ≤ array_max r) { blit r t (to_nat d) d p q {} {} {} }
      else { r }
    } else { r }
  }

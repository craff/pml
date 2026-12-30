// Merge of two arrays in a new array. This is proved to fill the result, but not to sort it.
include lib.bool
include lib.nat
include lib.nat_proofs
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.array
include lib.array_region
include lib.index
include lib.array_part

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

// A whole array which is not empty.
val fits_all : ∀lo hi∈uint64, lo ≤ hi ⇒ fits⟨lo,lo,hi - lo,hi⟩ =
  fun lo hi h { use sub_add hi lo; use add_comm (hi - lo) lo; use leq_refl64 lo; use leq_refl64 hi; qed }

//// Merge ///////////////////////////////////////////////////////////////////

// The next element is the one of [s] at [i], or the one of [t] at [j]?
val first_is : ∀a, (a ⇒ a ⇒ bool) ⇒ array⟨uint64,a⟩ ⇒ array⟨uint64,a⟩ ⇒ uint64 ⇒ uint64 ⇒ bool =
  fun cmp s t i j {
    if inside s i { if inside t j { cmp (array_get s i) (array_get t j) } else { true } }
    else { false } }

// This element. The first one of [s] is only used if there are no more elements.
val element : ∀a, ∀s∈array⟨uint64,a⟩, inside s (array_min s) ⇒ array⟨uint64,a⟩ ⇒ bool ⇒
    uint64 ⇒ uint64 ⇒ a =
  fun s hs t b i j {
    if b { if inside s i { array_get s i } else { array_get s (array_min s) } }
    else { if inside t j { array_get t j } else { array_get s (array_min s) } } }

val fits_part : ∀a, ∀lo hi∈uint64, ∀t∈between_part⟨uint64,a,lo,hi⟩, ∀p d∈uint64, fits⟨lo,p,d,hi⟩ ⇒
    inside t p =
  fun lo hi t p d h { use leq_trans64 p (p + d) hi {} {}; use inside_law t p; qed }

// Write the elements of [r], between [lo] and [hi], from the index [k]. The unary integer [n]
// is equal to [d], and is only for the termination.
val rec merge_from : ∀a, (a ⇒ a ⇒ bool) ⇒ ∀s∈array⟨uint64,a⟩, inside s (array_min s) ⇒
    array⟨uint64,a⟩ ⇒ ∀lo hi∈uint64, between_part⟨uint64,any,lo,hi⟩ ⇒ ∀n∈nat, ∀d k∈uint64,
    uint64 ⇒ uint64 ⇒ n ≡ to_nat d ⇒ fits⟨lo,k,d,hi⟩ ⇒ between_part⟨uint64,any,lo,hi⟩ =
  fun cmp s hs t lo hi r n d k i j hn h {
    use fits_part lo hi r k d {};
    let b = first_is cmp s t i j;
    let x = element s hs t b i j;
    let r' = part_update r k x;
    if d =? 0u64 { r' } else {
      use dec64 d {}; let l = to_nat (d - 1u64);
      case n {
        Zero → ✂
        S[m] →
          use fits_next lo k d hi {} {};
          let i' = if b { i + 1u64 } else { i };
          let j' = if b { j } else { j + 1u64 };
          merge_from cmp s hs t lo hi r' m (d - 1u64) (k + 1u64) i' j' {} {}
      }
    }
  }

// The elements before the index [k] have the type [a].
type before⟨a,r,k⟩ = ∀q∈index⟨uint64,r⟩, (k ≤ q) ≡ false ⇒ ∃x, x∈(a | x ≡ array_get r q)

val before_next : ∀a, ∀r∈part⟨uint64,any⟩, ∀k∈index⟨uint64,r⟩, ∀x∈a, before⟨a,r,k⟩ ⇒
    ∀q∈index⟨uint64,array_set r k x⟩, (k < q) ≡ false ⇒
    ∃y, y∈(a | y ≡ array_get (array_set r k x) q) =
  fun r k x h q hq {
    use inside_set r k x q; use inside_set r k x k;
    if k ≤ q { use leq_not_lt k q {} {}; use get_set_same r k x; x }
    else { use leq_refl64 k; use get_set_other r k x q (fun e { ✂ }); h q {} }
  }

val not_after : ∀k q last∈uint64, last ≡ k ⇒ q ≤ last ⇒ (k < q) ≡ false =
  fun k q last h1 h2 { if k < q { use lt_not_leq64 k q {}; ✂ } else { qed } }
val not_next : ∀k q∈uint64, (k + 1u64 ≤ q) ≡ false ⇒ (k < q) ≡ false =
  fun k q h { if k < q { use next_index k q {}; if k < k + 1u64 { ✂ } else { ✂ } } else { qed } }

val rec merge_filled : ∀a, ∀cmp∈(a ⇒ a ⇒ bool), ∀s∈array⟨uint64,a⟩, ∀hs∈(inside s (array_min s)),
    ∀t∈array⟨uint64,a⟩, ∀lo hi∈uint64, ∀r∈between_part⟨uint64,any,lo,hi⟩, ∀n∈nat, ∀d k i j∈uint64,
    ∀hn∈(n ≡ to_nat d), ∀h∈fits⟨lo,k,d,hi⟩, k + d ≡ hi ⇒
    before⟨a,r,k⟩ ⇒ filled⟨a,merge_from cmp s hs t lo hi r n d k i j hn h⟩ =
  fun cmp s hs t lo hi r n d k i j hn h e hr {
    let a such that s : array⟨uint64,a⟩;
    use fits_part lo hi r k d {};
    let b = first_is cmp s t i j;
    let x = element s hs t b i j;
    use update_part r k x; use min_set r k x; use max_set r k x;
    let r' = part_update r k x;
    if d =? 0u64 {
      use eq_equal d 0u64 {}; use add_zero k;
      fun q {
        use inside_set r k x q; use inside_law r q;
        if lo ≤ q { let h1 : (q ≤ hi) = {}; use not_after k q hi {} {};
                    before_next r k x hr q {} }
        else { ✂ } }
    } else {
      use dec64 d {}; let l = to_nat (d - 1u64);
      case n {
        Zero → ✂
        S[m] →
          use fits_next lo k d hi {} {};
          use not_zero d {}; use add_sub_assoc k 1u64 d;
          let i' = if b { i + 1u64 } else { i };
          let j' = if b { j } else { j + 1u64 };
          let k' = k + 1u64;
          let g : before⟨a,r',k'⟩ = fun q hq {
            use not_next k q {}; before_next r k x hr q {} };
          merge_filled cmp s hs t lo hi r' m (d - 1u64) (k + 1u64) i' j' {} {} {} g
      }
    }
  }

close merge_from merge_filled first_is element to_nat

// The array of [a], from a part which is filled.
val array_of_part : ∀a, ∀lo hi∈uint64, ∀r∈between_part⟨uint64,any,lo,hi⟩, lo ≤ hi ⇒
    filled⟨a,r⟩ ⇒ array⟨uint64,a⟩ =
  fun lo hi r h g {
    let a such that g : filled⟨a,r⟩;
    let t = part_array lo hi r; use bounds_array lo hi r;
    let g' : filled⟨a,t⟩ = fun k {
      use inside_law t k; use inside_law r k; use get_array lo hi r k; g k };
    array_filled t {} g'
  }

// The elements of [s] come before the ones of [t] that are not smaller. The first index of
// the result is 0.
val merge : ∀a, (a ⇒ a ⇒ bool) ⇒ array⟨uint64,a⟩ ⇒ array⟨uint64,a⟩ ⇒ array⟨uint64,a⟩ =
  fun cmp s t {
    let a such that s : array⟨uint64,a⟩;
    let i = array_min s; let j = array_min t;
    if inside s i { if inside t j {
      let d = ((array_max s - i) + (array_max t - j)) + 1u64;
      let r0 = array_new s 0u64 d;
      use zero_leq64 d; use min_new s 0u64 d {}; use max_new s 0u64 d {};
      use add_zero d; use add_comm d 0u64; use leq_refl64 d; use leq_refl64 0u64;
      let n = to_nat d;
      let r = merge_from cmp s {} t 0u64 d r0 n d 0u64 i j {} {};
      let g0 : before⟨a,r0,0u64⟩ = fun q hq { use zero_leq64 q; ✂ };
      let g : filled⟨a,r⟩ = merge_filled cmp s {} t 0u64 d r0 n d 0u64 i j {} {} {} g0;
      array_of_part 0u64 d r {} g
    } else { s } } else { t }
  }

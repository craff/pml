// Size, iteration and comparison of arrays, for all the types of indexes.
include lib.bool
include lib.comparison
include lib.nat
include lib.uint64
include lib.uint64_order
include lib.uint64_rec
include lib.array
include lib.index

// Number of elements, modulo 2^64.
val array_size : ∀i a, indexes⟨i⟩ ⇒ array⟨i,a⟩ ⇒ uint64 = fun ix t {
  ix.dist (array_min t) (array_max t) + 1u64 }

//// Iteration ///////////////////////////////////////////////////////////////

val rec #loop fold_region : ∀i a b, ∀ix∈indexes⟨i⟩, (b ⇒ a ⇒ b) ⇒ ∀t∈array⟨i,a⟩, ∀o, ∀k∈sized64⟨o⟩,
    ∀p∈i, fits⟨ix,t,p,k.int⟩ ⇒ b ⇒ b = fun ix f t k p h acc {
  let d = k.int; use fits_first ix t p d {};
  let acc = f acc (array_get t p);
  case k {
    0u64     → acc
    l + 1u64 → use fits_next ix t p d {} {}; let e = d - 1u64; show l.int ≡ e;
               fold_region ix f t l (ix.shift p 1u64) {} acc
  }
}
// The elements are taken in the order of the indexes.
val array_fold : ∀i a b, indexes⟨i⟩ ⇒ (b ⇒ a ⇒ b) ⇒ b ⇒ array⟨i,a⟩ ⇒ b = fun ix f acc t {
  let p = array_min t; let q = array_max t;
  if ix.leq p q { let d = ix.dist p q; use fits_all ix t {}; fold_region ix f t (sized d) p {} acc } else { acc } }
val array_iter : ∀i a, indexes⟨i⟩ ⇒ (a ⇒ {}) ⇒ array⟨i,a⟩ ⇒ {} = fun ix f t {
  array_fold ix (fun u x { f x }) {} t }

//// Comparison //////////////////////////////////////////////////////////////

// The first difference between two regions of the same size.
val rec #loop compare_region : ∀i j a, ∀ix∈indexes⟨i⟩, ∀jx∈indexes⟨j⟩, (a ⇒ a ⇒ cmp) ⇒
    ∀t∈array⟨i,a⟩, ∀u∈array⟨j,a⟩, ∀o, ∀k∈sized64⟨o⟩, ∀p∈i, ∀q∈j,
    fits⟨ix,t,p,k.int⟩ ⇒ fits⟨jx,u,q,k.int⟩ ⇒ cmp = fun ix jx f t u k p q h1 h2 {
  let d = k.int; use fits_first ix t p d {}; use fits_first jx u q d {};
  case f (array_get t p) (array_get u q) {
    Ls → Ls
    Gr → Gr
    Eq → case k {
      0u64     → Eq
      l + 1u64 → use fits_next ix t p d {} {}; use fits_next jx u q d {} {}; let e = d - 1u64; show l.int ≡ e;
                 compare_region ix jx f t u l (ix.shift p 1u64) (jx.shift q 1u64) {} {}
    }
  }
}

val fits_less : ∀i a, ∀ix∈indexes⟨i⟩, ∀t∈array⟨i,a⟩, ∀p∈i, ∀d e∈uint64, e ≤ d ⇒ fits⟨ix,t,p,d⟩ ⇒ fits⟨ix,t,p,e⟩ =
  fun ix t p d e h1 h2 { use leq_trans64 e d (ix.dist p (array_max t)) {} {}; qed }

// Lexicographic order of the elements. The indexes are not compared, and may have different types.
val array_compare : ∀i j a, indexes⟨i⟩ ⇒ indexes⟨j⟩ ⇒ (a ⇒ a ⇒ cmp) ⇒ array⟨i,a⟩ ⇒ array⟨j,a⟩ ⇒ cmp =
  fun ix jx f t u {
    let p = array_min t; let q = array_min u;
    if ix.leq p (array_max t) { if jx.leq q (array_max u) {
      let n = ix.dist p (array_max t); let m = jx.dist q (array_max u);
      use fits_all ix t {}; use fits_all jx u {};
      if n ≤ m {
        use fits_less jx u q m n {} {};
        case compare_region ix jx f t u (sized n) p q {} {} {
          Ls → Ls | Gr → Gr | Eq → if m ≤ n { Eq } else { Ls } }
      } else {
        use not_leq n m {}; use fits_less ix t p n m {} {};
        case compare_region ix jx f t u (sized m) p q {} {} { Ls → Ls | Gr → Gr | Eq → Gr }
      }
    } else { Gr } } else { if jx.leq q (array_max u) { Ls } else { Eq } }
  }
val array_equal : ∀i j a, indexes⟨i⟩ ⇒ indexes⟨j⟩ ⇒ (a ⇒ a ⇒ cmp) ⇒ array⟨i,a⟩ ⇒ array⟨j,a⟩ ⇒ bool =
  fun ix jx f t u {
    if array_size ix t =? array_size jx u {
      case array_compare ix jx f t u { Eq → true | Ls → false | Gr → false }
    } else { false }
  }

//// Laws ////////////////////////////////////////////////////////////////////

// The elements at the same distance from [p] and from [q] are equal for [f].
type equal_regions⟨ix:τ,jx:τ,f:τ,t:τ,u:τ,p:τ,q:τ,d:τ⟩ =
  ∀m∈(∃m, m∈(uint64 | m ≤ d)), f (array_get t (ix.shift p m)) (array_get u (jx.shift q m)) ≡ Eq
val rec compare_region_law : ∀i j a, ∀ix∈indexes⟨i⟩, ∀jx∈indexes⟨j⟩, ∀f∈(a ⇒ a ⇒ cmp),
    ∀t∈array⟨i,a⟩, ∀u∈array⟨j,a⟩, ∀o, ∀k∈sized64⟨o⟩, ∀p∈i, ∀q∈j,
    fits⟨ix,t,p,k.int⟩ ⇒ fits⟨jx,u,q,k.int⟩ ⇒ compare_region ix jx f t u k p q {} {} ≡ Eq ⇒
    equal_regions⟨ix,jx,f,t,u,p,q,k.int⟩ = fun ix jx f t u k p q h1 h2 h m {
  let d = k.int; use fits_first ix t p d {}; use fits_first jx u q d {};
  let x = array_get t p; let y = array_get u q; let hi = array_max t; let hj = array_max u;
  case f x y { Ls → ✂ | Gr → ✂ | Eq →
    if m =? 0u64 {
      use eq_equal m 0u64 {}; use shift_zero ix p hi {}; use shift_zero jx q hj {}; qed
    } else {
      case k {
        0u64     → use eq_equal d 0u64 {}; use zero_region m {}; use eq_refl64 m; ✂
        l + 1u64 →
          use fits_next ix t p d {} {}; use fits_next jx u q d {} {}; let e = d - 1u64; show l.int ≡ e;
          use index_apart ix p hi d {} {} {}; use index_apart jx q hj d {} {} {};
          use leq_trans64 m d (ix.dist p hi) {} {}; use leq_trans64 m d (jx.dist q hj) {} {};
          use shift_next ix p hi m {} {} {} {}; use shift_next jx q hj m {} {} {} {};
          use leq_pred64 m d {} {}; let p' = ix.shift p 1u64; let q' = jx.shift q 1u64;
          compare_region_law ix jx f t u l p' q' {} {} {} (m - 1u64)
      }
    }
  }
}
// The elements of equal arrays are equal for [f], one by one from the first ones.
val array_equal_law : ∀i j a, ∀ix∈indexes⟨i⟩, ∀jx∈indexes⟨j⟩, ∀f∈(a ⇒ a ⇒ cmp), ∀t∈array⟨i,a⟩, ∀u∈array⟨j,a⟩,
    ix.leq (array_min t) (array_max t) ⇒ array_equal ix jx f t u ⇒
    equal_regions⟨ix,jx,f,t,u,array_min t,array_min u,ix.dist (array_min t) (array_max t)⟩ =
  fun ix jx f t u h0 h {
    let p = array_min t; let q = array_min u; let n = ix.dist p (array_max t); let m = jx.dist q (array_max u);
    let c = array_size ix t; let d = array_size jx u; use add_sub n 1u64; use add_sub m 1u64;
    if c =? d {
      use eq_equal c d {}; show n ≡ m; use leq_refl64 n;
      if jx.leq q (array_max u) {
        use fits_all ix t {}; use fits_all jx u {};
        case compare_region ix jx f t u (sized n) p q {} {} {
          Ls → ✂ | Gr → ✂ | Eq → compare_region_law ix jx f t u (sized n) p q {} {} {} }
      } else { ✂ }
    } else { ✂ }
  }
close fold_region compare_region

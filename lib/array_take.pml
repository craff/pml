// The [n] elements of an array, or of a part of an array, from an index: as in lib/array_list.pml, but there may be none.
include lib.bool
include lib.list
include lib.list_proofs
include lib.nat
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.array
include lib.index
include lib.array_part

// The [n] elements from the index [p] are between [lo] and [hi].
type region⟨ix:τ,lo:τ,hi:τ,p:τ,n:τ⟩ = (n =? 0u64 || ((ix.leq lo p && ix.leq p hi) && n - 1u64 ≤ ix.dist p hi)) ≡ true

val region_inside : ∀i a, ∀ix∈indexes⟨i⟩, ∀lo hi∈i, ∀t∈between_part⟨i,a,lo,hi⟩, ∀p∈i, ∀n∈uint64, ¬ n =? 0u64 ⇒
    region⟨ix,lo,hi,p,n⟩ ⇒ inside t p = fun ix lo hi t p n h1 h2 { use inside_bounds ix lo hi t p {} {}; qed }
val region_rest : ∀i, ∀ix∈indexes⟨i⟩, ∀lo hi p∈i, ∀n∈uint64, ¬ n =? 0u64 ⇒ region⟨ix,lo,hi,p,n⟩ ⇒
    region⟨ix,lo,hi,ix.shift p 1u64,n - 1u64⟩ = fun ix lo hi p n h1 h2 {
  let d = n - 1u64;
  if d =? 0u64 { qed } else {
    use index_apart ix p hi d {} {} {}; let s = index_step ix p hi {} {}; use s.below; use s.above; use s.dist;
    let q = ix.shift p 1u64; use index_trans ix lo p q {} {}; use leq_pred64 d (ix.dist p hi) {} {}; qed } }

val rec take_from : ∀i a, ∀ix∈indexes⟨i⟩, ∀lo hi∈i, ∀t∈between_part⟨i,a,lo,hi⟩, ∀o, ∀k∈sized64⟨o⟩, ∀p∈i,
    region⟨ix,lo,hi,p,k.int⟩ ⇒ list⟨a⟩ = fun ix lo hi t k p h {
  let n = k.int;
  case k {
    0u64     → []
    l + 1u64 →
      use region_inside ix lo hi t p n {} {}; use region_rest ix lo hi p n {} {}; let d = n - 1u64; show l.int ≡ d;
      array_get t p :: take_from ix lo hi t l (ix.shift p 1u64) {} } }
val rec take_same : ∀i a, ∀ix∈indexes⟨i⟩, ∀lo hi∈i, ∀t∈between_part⟨i,a,lo,hi⟩, ∀o1, ∀k∈sized64⟨o1⟩, ∀o2, ∀l∈sized64⟨o2⟩, ∀p∈i,
    region⟨ix,lo,hi,p,k.int⟩ ⇒ k.int ≡ l.int ⇒
    take_from ix lo hi t k p {} ≡ take_from ix lo hi t l p {} = fun ix lo hi t k l p {
  let n = k.int;
  case k {
    0u64     → fun h e { case l { 0u64 → qed | _ + 1u64 → qed } }
    k + 1u64 →
      case l {
        0u64     → fun h e { ✂ }
        l + 1u64 →
          fun h e {
            use region_inside ix lo hi t p n {} {}; use region_rest ix lo hi p n {} {}; let d = n - 1u64; show k.int ≡ d;
            use take_same ix lo hi t k l (ix.shift p 1u64) {} {}; qed } } } }

val taken : ∀i a, ∀ix∈indexes⟨i⟩, ∀lo hi∈i, ∀t∈between_part⟨i,a,lo,hi⟩, ∀p∈i, ∀n∈uint64, region⟨ix,lo,hi,p,n⟩ ⇒ list⟨a⟩ =
  fun ix lo hi t p n h { take_from ix lo hi t (sized n) p {} }
val taken_none : ∀i a, ∀ix∈indexes⟨i⟩, ∀lo hi∈i, ∀t∈between_part⟨i,a,lo,hi⟩, ∀p∈i, taken ix lo hi t p 0u64 {} ≡ [] =
  fun ix lo hi t p { qed }
val taken_next : ∀i a, ∀ix∈indexes⟨i⟩, ∀lo hi∈i, ∀t∈between_part⟨i,a,lo,hi⟩, ∀p∈i, ∀n∈uint64, region⟨ix,lo,hi,p,n⟩ ⇒
    ¬ n =? 0u64 ⇒ taken ix lo hi t p n {} ≡ array_get t p :: taken ix lo hi t (ix.shift p 1u64) (n - 1u64) {} =
    fun ix lo hi t p n h1 h2 {
  use region_inside ix lo hi t p n {} {}; use region_rest ix lo hi p n {} {};
  let f : (∀o, ∀k∈sized64⟨o⟩, k.int ≡ n ⇒
           take_from ix lo hi t k p {} ≡ array_get t p :: taken ix lo hi t (ix.shift p 1u64) (n - 1u64) {}) = fun k {
    case k {
      0u64     → fun e { ✂ }
      l + 1u64 → fun e {
        let d = n - 1u64; show l.int ≡ d; use take_same ix lo hi t l (sized d) (ix.shift p 1u64) {} {}; qed } } };
  f (sized n) {} }
close take_from take_same taken

//// In two parts ///////////////////////////////////////////////////////////

// A smaller region, and the end of a region.
val region_less : ∀i, ∀ix∈indexes⟨i⟩, ∀lo hi p∈i, ∀c n∈uint64, c ≤ n ⇒ region⟨ix,lo,hi,p,n⟩ ⇒ region⟨ix,lo,hi,p,c⟩ =
  fun ix lo hi p c n h1 h2 {
    if c =? 0u64 { qed } else {
      if n =? 0u64 { use eq_equal n 0u64 {}; use zero_region c {}; ✂ } else {
        use leq_pred64 c n {} {}; use leq_trans64 (c - 1u64) (n - 1u64) (ix.dist p hi) {} {}; qed } } }

// The subtractions in another order.
val sub_swap : ∀n c∈uint64, (n - c) - 1u64 ≡ (n - 1u64) - c = fun n c {
  let y = (n - 1u64) - c; use sub_add (n - 1u64) c; use sub_add n 1u64; use add_assoc y c 1u64; use add_comm c 1u64;
  use add_assoc y 1u64 c; use add_sub (y + 1u64) c; use add_sub y 1u64; qed }
val sub_both : ∀n c∈uint64, (n - 1u64) - (c - 1u64) ≡ n - c = fun n c {
  let d = c - 1u64; let y = (n - 1u64) - d; use sub_add c 1u64; use sub_add (n - 1u64) d; use sub_add n 1u64;
  use add_assoc y d 1u64; use add_sub y c; qed }
val sub_none : ∀n c∈uint64, c ≤ n ⇒ n - c =? 0u64 ⇒ c ≡ n = fun n c h1 h2 {
  let d = n - c; use eq_equal d 0u64 {}; use sub_add n c; use add_comm 0u64 c; use add_zero c; qed }
val leq_before : ∀n c∈uint64, c ≤ n ⇒ ¬ n - c =? 0u64 ⇒ c ≤ n - 1u64 = fun n c h1 h2 {
  if n =? 0u64 { use eq_equal n 0u64 {}; use zero_region c {}; use sub_self 0u64; use eq_refl64 0u64; ✂ } else {
    use before_leq c n {};
    if n ≤ c { use leq_anti64 c n {} {}; use sub_self n; use eq_refl64 0u64; ✂ } else { qed } } }

val region_after : ∀i, ∀ix∈indexes⟨i⟩, ∀lo hi p∈i, ∀c n∈uint64, c ≤ n ⇒ region⟨ix,lo,hi,p,n⟩ ⇒
    region⟨ix,lo,hi,ix.shift p c,n - c⟩ = fun ix lo hi p c n h1 h2 {
  if n - c =? 0u64 { qed } else {
    use leq_before n c {} {}; let m = n - 1u64; let z = ix.shift p c;
    if n =? 0u64 { use eq_equal n 0u64 {}; use zero_region c {}; use sub_self 0u64; use eq_refl64 0u64; ✂ } else {
      use leq_trans64 c m (ix.dist p hi) {} {}; let s = index_shift ix p hi c {} {}; use s.below; use s.above;
      use index_trans ix lo p z {} {}; let a = ix.code p; let b = ix.code hi;
      use ix.order p hi; use ix.diff p hi {}; use ix.move p hi c {} {}; use ix.order z hi; use ix.diff z hi {};
      use rest_leq a m c b {} {} {}; use sub_swap n c; qed } } }

// The [c] first elements, and the other ones.
val rec taken_split : ∀i a, ∀ix∈indexes⟨i⟩, ∀lo hi∈i, ∀t∈between_part⟨i,a,lo,hi⟩, ∀o, ∀k∈sized64⟨o⟩, ∀p∈i, ∀c n∈uint64, k.int ≡ c ⇒
    c ≤ n ⇒ region⟨ix,lo,hi,p,n⟩ ⇒ region⟨ix,lo,hi,p,c⟩ ⇒ region⟨ix,lo,hi,ix.shift p c,n - c⟩ ⇒
    taken ix lo hi t p n {} ≡ taken ix lo hi t p c {} @ taken ix lo hi t (ix.shift p c) (n - c) {} =
  fun ix lo hi t k p c n e h1 h2 h3 h4 {
    case k {
      0u64     →
        use eq_equal c 0u64 {}; use sub_zero64 n; use taken_none ix lo hi t p; use taken_none ix lo hi t (ix.shift p 0u64);
        if n =? 0u64 { use eq_equal n 0u64 {}; qed } else { use shift_zero ix p hi {}; qed }
      l + 1u64 →
        let d = c - 1u64; show l.int ≡ d;
        if n =? 0u64 { use eq_equal n 0u64 {}; use zero_region c {}; use eq_refl64 0u64; ✂ } else {
          let m = n - 1u64; let p' = ix.shift p 1u64; let q = ix.shift p' d; use region_rest ix lo hi p n {} {};
          use region_rest ix lo hi p c {} {};
          use leq_pred64 c n {} {}; use region_after ix lo hi p' d m {} {}; use sub_both n c;
          use region_inside ix lo hi t p n {} {}; use taken_next ix lo hi t p n {} {}; use taken_next ix lo hi t p c {} {};
          use taken_split ix lo hi t l p' d m {} {} {} {} {};
          if n - c =? 0u64 {
            let z = n - c; use eq_equal z 0u64 {}; use taken_none ix lo hi t q; let r = ix.shift p c;
            use taken_none ix lo hi t r;
            let x = array_get t p; let u = taken ix lo hi t p' d {}; let v = taken ix lo hi t p' m {};
            show v ≡ u @ []; show taken ix lo hi t p n {} ≡ x :: v; show taken ix lo hi t p c {} ≡ x :: u; qed
          } else {
            use leq_before n c {} {}; use leq_trans64 c m (ix.dist p hi) {} {}; use index_apart ix p hi c {} {} {};
            use shift_next ix p hi c {} {} {} {}; qed } } } }

// The last element.
val one_more : ∀n∈uint64, n - (n - 1u64) ≡ 1u64 = fun n {
  let d = n - 1u64; use sub_add n 1u64; use add_comm d 1u64; use add_sub 1u64 d; qed }
val taken_last : ∀i a, ∀ix∈indexes⟨i⟩, ∀lo hi∈i, ∀t∈between_part⟨i,a,lo,hi⟩, ∀p∈i, ∀n∈uint64, ¬ n =? 0u64 ⇒
    region⟨ix,lo,hi,p,n⟩ ⇒ region⟨ix,lo,hi,p,n - 1u64⟩ ⇒ inside t (ix.shift p (n - 1u64)) ⇒
    taken ix lo hi t p n {} ≡ taken ix lo hi t p (n - 1u64) {} @ (array_get t (ix.shift p (n - 1u64)) :: []) =
  fun ix lo hi t p n h1 h2 h3 h4 {
    let d = n - 1u64; let q = ix.shift p d; use leq_pred_self n {}; use region_after ix lo hi p d n {} {};
    use one_more n; use taken_split ix lo hi t (sized d) p d n {} {} {} {} {};
    use eq_refl64 1u64; use region_rest ix lo hi q 1u64 {} {}; use taken_next ix lo hi t q 1u64 {} {};
    use sub_self 1u64; use taken_none ix lo hi t (ix.shift q 1u64); qed }
val last_inside : ∀i a, ∀ix∈indexes⟨i⟩, ∀lo hi∈i, ∀t∈between_part⟨i,a,lo,hi⟩, ∀p∈i, ∀n∈uint64, ¬ n =? 0u64 ⇒
    region⟨ix,lo,hi,p,n⟩ ⇒ inside t (ix.shift p (n - 1u64)) = fun ix lo hi t p n h1 h2 {
  let d = n - 1u64; let q = ix.shift p d; use leq_pred_self n {}; use region_after ix lo hi p d n {} {}; use one_more n;
  region_inside ix lo hi t q 1u64 {} {} }

// The list only depends on the elements of the region.
val rec taken_equal : ∀i a, ∀ix∈indexes⟨i⟩, ∀lo hi lo' hi'∈i, ∀t∈between_part⟨i,a,lo,hi⟩, ∀u∈between_part⟨i,a,lo',hi'⟩,
    (∀k∈index⟨i,u⟩, array_get t k ≡ array_get u k) ⇒ ∀o, ∀k∈sized64⟨o⟩, ∀p∈i, ∀n∈uint64, k.int ≡ n ⇒
    region⟨ix,lo,hi,p,n⟩ ⇒ region⟨ix,lo',hi',p,n⟩ ⇒ taken ix lo hi t p n {} ≡ taken ix lo' hi' u p n {} =
  fun ix lo hi lo' hi' t u g k p n e h1 h2 {
    case k {
      0u64     → use eq_equal n 0u64 {}; use taken_none ix lo hi t p; use taken_none ix lo' hi' u p; qed
      l + 1u64 →
        let d = n - 1u64; show l.int ≡ d; use region_rest ix lo hi p n {} {}; use region_rest ix lo' hi' p n {} {};
        use region_inside ix lo hi t p n {} {}; use region_inside ix lo' hi' u p n {} {}; use g p;
        use taken_next ix lo hi t p n {} {}; use taken_next ix lo' hi' u p n {} {};
        use taken_equal ix lo hi lo' hi' t u g l (ix.shift p 1u64) d {} {} {}; qed } }

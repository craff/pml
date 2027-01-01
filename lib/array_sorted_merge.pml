// Merge of two arrays in a new one, for all the types of indexes: they may be different for the three arrays. The
// elements of the result are the ones that lib/list_merge.pml gives.
include lib.bool
include lib.error
include lib.nat
include lib.nat_proofs
include lib.order
include lib.list
include lib.list_merge
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.array
include lib.index
include lib.array_blit
include lib.array_list
include lib.array_fill

//// Sizes ///////////////////////////////////////////////////////////////////

// There are [n + 1] and [m + 1] elements, and [d + 1] places for them.
type places⟨n:τ,m:τ,d:τ⟩ = to_nat d ≡ S[to_nat n +ₙ to_nat m]
val places_pos : ∀n m d∈uint64, places⟨n,m,d⟩ ⇒ ¬ d =? 0u64 = fun n m d h {
  use to_nat_zero; use eq_nat d 0u64; let s = to_nat n +ₙ to_nat m; qed }
val places_swap : ∀n m d∈uint64, places⟨n,m,d⟩ ⇒ places⟨m,n,d⟩ = fun n m d h {
  use nat_add_comm (to_nat n) (to_nat m); qed }
// After one of the [n + 1] elements.
val places_next : ∀n m d∈uint64, ¬ n =? 0u64 ⇒ places⟨n,m,d⟩ ⇒ places⟨n - 1u64,m,d - 1u64⟩ = fun n m d h1 h2 {
  use places_pos n m d {}; use dec64 d {}; use dec64 n {}; let e = to_nat (d - 1u64); let a = to_nat (n - 1u64);
  let b = to_nat m; let s = a +ₙ b; show S[e] ≡ S[S[s]]; qed }
val places_last : ∀m d∈uint64, places⟨0u64,m,d⟩ ⇒ d - 1u64 ≡ m = fun m d h {
  use places_pos 0u64 m d {}; use dec64 d {}; use to_nat_zero; let e = d - 1u64; let a = to_nat e; let b = to_nat m;
  show S[a] ≡ S[b]; use to_nat_inj e m {}; qed }

//// Merge ///////////////////////////////////////////////////////////////////

// The elements of [s] from [p], and the ones of [t] from [q], go to the indexes of [r] from [c]. When one of the regions
// is finished, the other one is copied.
val rec #loop merge_from : ∀i j k a, ∀ix∈indexes⟨i⟩, ∀jx∈indexes⟨j⟩, ∀kx∈indexes⟨k⟩, total_preorder⟨a⟩ ⇒
    ∀r∈array⟨k,any⟩, ∀s∈array⟨i,a⟩, ∀t∈array⟨j,a⟩, ∀o1, ∀n∈sized64⟨o1⟩, ∀o2, ∀m∈sized64⟨o2⟩, ∀p∈i, ∀q∈j, ∀c∈k, ∀d∈uint64,
    fits⟨ix,s,p,n.int⟩ ⇒ fits⟨jx,t,q,m.int⟩ ⇒ fits⟨kx,r,c,d⟩ ⇒ places⟨n.int,m.int,d⟩ ⇒ array⟨k,any⟩ =
  fun ix jx kx o r s t n m p q c d h1 h2 h3 h {
    let a = n.int; let b = m.int; use fits_first ix s p a {}; use fits_first jx t q b {}; use fits_first kx r c d {};
    use places_pos a b d {}; let c' = kx.shift c 1u64; let e = d - 1u64;
    let x = array_get s p; let y = array_get t q;
    if o.cmp x y {
      use min_set r c x; use max_set r c x; let r' = array_update r c x; use fits_next kx r' c d {} {};
      case n {
        0u64     → use eq_equal a 0u64 {}; use places_last b d {}; blit jx kx r' t m q c' {} {}
        n + 1u64 →
          use fits_next ix s p a {} {}; let a' = a - 1u64; show n.int ≡ a'; use places_next a b d {} {};
          merge_from ix jx kx o r' s t n m (ix.shift p 1u64) q c' e {} {} {} {} }
    } else {
      use min_set r c y; use max_set r c y; let r' = array_update r c y; use fits_next kx r' c d {} {};
      use places_swap a b d {};
      case m {
        0u64     → use eq_equal b 0u64 {}; use places_last a d {}; blit ix kx r' s n p c' {} {}
        m + 1u64 →
          use fits_next jx t q b {} {}; let b' = b - 1u64; show m.int ≡ b'; use places_next b a d {} {};
          use places_swap b' a e {};
          merge_from ix jx kx o r' s t n m p (jx.shift q 1u64) c' e {} {} {} {} } } }

//// Laws ////////////////////////////////////////////////////////////////////

val rec merge_bounds : ∀i j k a, ∀ix∈indexes⟨i⟩, ∀jx∈indexes⟨j⟩, ∀kx∈indexes⟨k⟩, ∀o∈total_preorder⟨a⟩,
    ∀r∈array⟨k,any⟩, ∀s∈array⟨i,a⟩, ∀t∈array⟨j,a⟩, ∀o1, ∀n∈sized64⟨o1⟩, ∀o2, ∀m∈sized64⟨o2⟩, ∀p∈i, ∀q∈j, ∀c∈k, ∀d∈uint64,
    fits⟨ix,s,p,n.int⟩ ⇒ fits⟨jx,t,q,m.int⟩ ⇒ fits⟨kx,r,c,d⟩ ⇒ places⟨n.int,m.int,d⟩ ⇒
    has_bounds⟨merge_from ix jx kx o r s t n m p q c d {} {} {} {},array_min r,array_max r⟩ =
  fun ix jx kx o r s t n m p q c d h1 h2 h3 h {
    let a = n.int; let b = m.int; use fits_first ix s p a {}; use fits_first jx t q b {}; use fits_first kx r c d {};
    use places_pos a b d {}; let c' = kx.shift c 1u64; let e = d - 1u64;
    let x = array_get s p; let y = array_get t q;
    if o.cmp x y {
      use min_set r c x; use max_set r c x; let r' = array_update r c x; use fits_next kx r' c d {} {};
      case n {
        0u64     → use eq_equal a 0u64 {}; use places_last b d {}; use blit_bounds jx kx r' t m q c' {} {}; qed
        n + 1u64 →
          use fits_next ix s p a {} {}; let a' = a - 1u64; show n.int ≡ a'; use places_next a b d {} {};
          let p' = ix.shift p 1u64; use merge_bounds ix jx kx o r' s t n m p' q c' e {} {} {} {}; qed }
    } else {
      use min_set r c y; use max_set r c y; let r' = array_update r c y; use fits_next kx r' c d {} {};
      use places_swap a b d {};
      case m {
        0u64     → use eq_equal b 0u64 {}; use places_last a d {}; use blit_bounds ix kx r' s n p c' {} {}; qed
        m + 1u64 →
          use fits_next jx t q b {} {}; let b' = b - 1u64; show m.int ≡ b'; use places_next b a d {} {};
          use places_swap b' a e {}; let q' = jx.shift q 1u64; use merge_bounds ix jx kx o r' s t n m p q' c' e {} {} {} {}; qed } } }

// An index that is not in a region is not in the same one without its first index.
val later_apart : ∀i, ∀ix∈indexes⟨i⟩, ∀q hi∈i, ∀d∈uint64, ∀n∈i, ix.leq q hi ⇒ d ≤ ix.dist q hi ⇒ ¬ d =? 0u64 ⇒
    ¬ in_region ix q d n ⇒ ¬ in_region ix (ix.shift q 1u64) (d - 1u64) n = fun ix q hi d n h1 h2 h3 h {
  use index_apart ix q hi d {} {} {}; let q' = ix.shift q 1u64; let e = d - 1u64;
  if in_region ix q' e n { let s = region_next ix q hi n d {} {} {} {}; ✂ } else { qed } }

// The other elements do not change.
val rec merge_other : ∀i j k a, ∀ix∈indexes⟨i⟩, ∀jx∈indexes⟨j⟩, ∀kx∈indexes⟨k⟩, ∀o∈total_preorder⟨a⟩,
    ∀r∈array⟨k,any⟩, ∀s∈array⟨i,a⟩, ∀t∈array⟨j,a⟩, ∀o1, ∀n∈sized64⟨o1⟩, ∀o2, ∀m∈sized64⟨o2⟩, ∀p∈i, ∀q∈j, ∀c∈k, ∀d∈uint64,
    fits⟨ix,s,p,n.int⟩ ⇒ fits⟨jx,t,q,m.int⟩ ⇒ fits⟨kx,r,c,d⟩ ⇒ places⟨n.int,m.int,d⟩ ⇒
    ∀l∈index⟨k,r⟩, ¬ in_region kx c d l ⇒ array_get (merge_from ix jx kx o r s t n m p q c d {} {} {} {}) l ≡ array_get r l =
  fun ix jx kx o r s t n m p q c d h1 h2 h3 h l hl {
    let a = n.int; let b = m.int; use fits_first ix s p a {}; use fits_first jx t q b {}; use fits_first kx r c d {};
    use places_pos a b d {}; let c' = kx.shift c 1u64; let e = d - 1u64;
    let x = array_get s p; let y = array_get t q; let hi = array_max r;
    if o.cmp x y {
      use min_set r c x; use max_set r c x; let r' = array_update r c x; use fits_next kx r' c d {} {};
      use inside_set r c x l; use region_first kx c d; use get_set_other r c x l (fun e { ✂ }); use later_apart kx c hi d l {} {} {} {};
      case n {
        0u64     → use eq_equal a 0u64 {}; use places_last b d {}; use blit_other jx kx r' t m q c' {} {} l {}; qed
        n + 1u64 →
          use fits_next ix s p a {} {}; let a' = a - 1u64; show n.int ≡ a'; use places_next a b d {} {};
          let p' = ix.shift p 1u64; use merge_other ix jx kx o r' s t n m p' q c' e {} {} {} {} l {}; qed }
    } else {
      use min_set r c y; use max_set r c y; let r' = array_update r c y; use fits_next kx r' c d {} {};
      use inside_set r c y l; use region_first kx c d; use get_set_other r c y l (fun e { ✂ }); use later_apart kx c hi d l {} {} {} {};
      use places_swap a b d {};
      case m {
        0u64     → use eq_equal b 0u64 {}; use places_last a d {}; use blit_other ix kx r' s n p c' {} {} l {}; qed
        m + 1u64 →
          use fits_next jx t q b {} {}; let b' = b - 1u64; show m.int ≡ b'; use places_next b a d {} {};
          use places_swap b' a e {}; let q' = jx.shift q 1u64; use merge_other ix jx kx o r' s t n m p q' c' e {} {} {} {} l {}; qed } } }
// The elements of the result.
val rec merge_list : ∀i j k a, ∀ix∈indexes⟨i⟩, ∀jx∈indexes⟨j⟩, ∀kx∈indexes⟨k⟩, ∀o∈total_preorder⟨a⟩,
    ∀r∈array⟨k,any⟩, ∀s∈array⟨i,a⟩, ∀t∈array⟨j,a⟩, ∀o1, ∀n∈sized64⟨o1⟩, ∀o2, ∀m∈sized64⟨o2⟩, ∀p∈i, ∀q∈j, ∀c∈k, ∀d∈uint64,
    fits⟨ix,s,p,n.int⟩ ⇒ fits⟨jx,t,q,m.int⟩ ⇒ fits⟨kx,r,c,d⟩ ⇒ places⟨n.int,m.int,d⟩ ⇒
    listed kx (merge_from ix jx kx o r s t n m p q c d {} {} {} {}) (sized d) c {} ≡ merge o (listed ix s n p {}) (listed jx t m q {}) =
  fun ix jx kx o r s t n m p q c d h1 h2 h3 h {
    let a = n.int; let b = m.int; use fits_first ix s p a {}; use fits_first jx t q b {}; use fits_first kx r c d {};
    use places_pos a b d {}; let c' = kx.shift c 1u64; let e = d - 1u64; use first_apart kx c (array_max r) d {} {} {};
    let x = array_get s p; let y = array_get t q; let u = merge_from ix jx kx o r s t n m p q c d {} {} {} {};
    use merge_bounds ix jx kx o r s t n m p q c d {} {} {} {};
    use fits_next kx u c d {} {}; use listed_next kx u c d (sized d) {} {} {};
    let l1 = listed_first ix s n p {}; let l2 = listed_first jx t m q {};
    if o.cmp x y {
      use min_set r c x; use max_set r c x; use inside_set r c x c; use get_set_same r c x;
      let r' = array_update r c x; use fits_next kx r' c d {} {};
      case n {
        0u64     →
          use eq_equal a 0u64 {}; use places_last b d {}; use blit_other jx kx r' t m q c' {} {} c {};
          use listed_same kx u (sized e) m c' {} {}; use listed_blit jx kx r' t m q c' {} {}; qed
        n + 1u64 →
          use fits_next ix s p a {} {}; let a' = a - 1u64; show n.int ≡ a'; use places_next a b d {} {};
          let p' = ix.shift p 1u64; use merge_other ix jx kx o r' s t n m p' q c' e {} {} {} {} c {};
          use merge_list ix jx kx o r' s t n m p' q c' e {} {} {} {}; qed }
    } else {
      use min_set r c y; use max_set r c y; use inside_set r c y c; use get_set_same r c y;
      let r' = array_update r c y; use fits_next kx r' c d {} {}; use places_swap a b d {};
      case m {
        0u64     →
          use eq_equal b 0u64 {}; use places_last a d {}; use blit_other ix kx r' s n p c' {} {} c {};
          use listed_same kx u (sized e) n c' {} {}; use listed_blit ix kx r' s n p c' {} {}; qed
        m + 1u64 →
          use fits_next jx t q b {} {}; let b' = b - 1u64; show m.int ≡ b'; use places_next b a d {} {};
          use places_swap b' a e {}; let q' = jx.shift q 1u64;
          use merge_other ix jx kx o r' s t n m p q' c' e {} {} {} {} c {};
          use merge_list ix jx kx o r' s t n m p q' c' e {} {} {} {}; qed } } }

//// The new array ///////////////////////////////////////////////////////////

// The first index of an array, or [q] if it is empty.
val first_index : ∀k a, indexes⟨k⟩ ⇒ array⟨k,a⟩ ⇒ k ⇒ k = fun kx t q {
  let p = array_min t; if kx.leq p (array_max t) { p } else { q } }
// An array with the first index [q] and the elements of the list [l].
type with_list⟨k,a,kx:τ,q:τ,l:τ⟩ = ∃u, u∈((array⟨k,a⟩ | first_index kx u q ≡ q) | array_to_list kx u ≡ l)
// The array [r] has [d + 1] elements from the index [q].
val finished : ∀k a, ∀kx∈indexes⟨k⟩, ∀r∈array⟨k,any⟩, ∀q e∈k, ∀d∈uint64, has_bounds⟨r,q,e⟩ ⇒ kx.leq q e ⇒ kx.dist q e ≡ d ⇒
    fits⟨kx,r,q,d⟩ ⇒ filled⟨k,a,r⟩ ⇒ ∀l:τ, listed kx r (sized d) q {} ≡ l ⇒ with_list⟨k,a,kx,q,l⟩ =
  fun kx r q e d h0 h1 h2 h3 g h4 { array_filled kx r {} g }
// Nothing is computed: the list is only in the proof.
val filled_from : ∀k a, ∀kx∈indexes⟨k⟩, ∀r∈array⟨k,any⟩, ∀q e∈k, ∀d∈uint64, has_bounds⟨r,q,e⟩ ⇒ kx.leq q e ⇒ kx.dist q e ≡ d ⇒
    fits⟨kx,r,q,d⟩ ⇒ ∀l∈list⟨a⟩, listed kx r (sized d) q {} ≡ l ⇒ filled⟨k,a,r⟩ =
  fun kx r q e d h0 h1 h2 h3 l h4 { filled_list kx r l {} }

// A new array with [d + 1] indexes from [q].
type new_array⟨k,kx:τ,q:τ,e:τ,d:τ⟩ = ∃r, r∈((array⟨k,any⟩ | array_min r ≡ q) | array_max r ≡ e)
type last_index⟨kx:τ,q:τ,e:τ,d:τ⟩ = {} | kx.leq q e | kx.dist q e ≡ d
val last_of : ∀k, ∀kx∈indexes⟨k⟩, ∀q∈k, ∀d∈uint64, d ≤ kx.dist q kx.last ⇒ last_index⟨kx,q,kx.shift q d,d⟩ = fun kx q d h {
  use kx.top q; let s = index_shift kx q kx.last d {} {}; use s.below; use s.dist; qed }

// The same elements from the index [q].
val from_index : ∀i k a, ∀ix∈indexes⟨i⟩, ∀kx∈indexes⟨k⟩, array⟨k,a⟩ ⇒ ∀t∈array⟨i,a⟩, ix.leq (array_min t) (array_max t) ⇒
    ∀q∈k, ix.dist (array_min t) (array_max t) ≤ kx.dist q kx.last ⇒ with_list⟨k,a,kx,q,array_to_list ix t⟩ =
  fun ix kx model t h q h1 {
    let p = array_min t; let d = ix.dist p (array_max t); let e = kx.shift q d; use last_of kx q d {}; use fits_all ix t {};
    use index_refl kx q; use leq_refl64 d; let r0 = kx.new model q e; use new_bounds kx model q e {};
    let r = blit ix kx r0 t (sized d) p q {} {}; use blit_bounds ix kx r0 t (sized d) p q {} {};
    use listed_blit ix kx r0 t (sized d) p q {} {};
    let k such that kx : indexes⟨k⟩; let a such that model : array⟨k,a⟩;
    let g : filled⟨k,a,r⟩ = fun n { filled_from kx r q e d {} {} {} {} (array_to_list ix t) {} n };
    finished kx r q e d {} {} {} {} g {} }

// Are there enough indexes from [q] for the elements of [s] and [t]?
val merge_room : ∀i j a b, indexes⟨i⟩ ⇒ indexes⟨j⟩ ⇒ array⟨i,a⟩ ⇒ array⟨j,b⟩ ⇒ i ⇒ bool = fun ix jx s t q {
  let n = ix.dist (array_min s) (array_max s); let m = jx.dist (array_min t) (array_max t); let room = ix.dist q ix.last;
  if ix.leq (array_min s) (array_max s) {
    if jx.leq (array_min t) (array_max t) { n < room && m ≤ room - (n + 1u64) } else { n ≤ room }
  } else { if jx.leq (array_min t) (array_max t) { m ≤ room } else { true } } }

type sum⟨n:τ,m:τ,room:τ,d:τ⟩ = { below : d ≤ room ; size : places⟨n,m,d⟩ }
val sum_places : ∀n m room∈uint64, n < room ⇒ m ≤ room - (n + 1u64) ⇒ sum⟨n,m,room,(n + 1u64) + m⟩ =
  fun n m room h1 h2 {
    let c = n + 1u64; use next_index n room {}; use shift_leq c room m {} {}; use lt_pos n c {}; use to_nat_succ c {};
    use add_sub n 1u64; use add_nat c m {}; { below = {}, size = {} } }

// The elements of both arrays, in the order of the lists: if the arrays are sorted, the result is sorted, and the elements
// of [s] are before the equal ones of [t]. The first index is [q]: it fails if there are not enough indexes after it.
val array_merge : ∀i j a, ∀ix∈indexes⟨i⟩, ∀jx∈indexes⟨j⟩, ∀o∈total_preorder⟨a⟩, ∀s∈array⟨i,a⟩, ∀t∈array⟨j,a⟩, ∀q∈i,
    neg⟨¬ merge_room ix jx s t q⟩ → with_list⟨i,a,ix,q,merge o (array_to_list ix s) (array_to_list jx t)⟩ =
  fun ix jx o s t q fail {
    let i such that ix : indexes⟨i⟩; let a such that s : array⟨i,a⟩;
    let p1 = array_min s; let p2 = array_min t;
    if merge_room ix jx s t q {
      if ix.leq p1 (array_max s) {
        if jx.leq p2 (array_max t) {
          let n = ix.dist p1 (array_max s); let m = jx.dist p2 (array_max t); let room = ix.dist q ix.last;
          let h = sum_places n m room {} {}; use h.below; use h.size; let d = (n + 1u64) + m;
          let e = ix.shift q d; use last_of ix q d {}; use fits_all ix s {}; use fits_all jx t {};
          use index_refl ix q; use leq_refl64 d; let r0 = ix.new s q e; use new_bounds ix s q e {};
          let r = merge_from ix jx ix o r0 s t (sized n) (sized m) p1 p2 q d {} {} {} {};
          use merge_bounds ix jx ix o r0 s t (sized n) (sized m) p1 p2 q d {} {} {} {};
          use merge_list ix jx ix o r0 s t (sized n) (sized m) p1 p2 q d {} {} {} {};
          let g : filled⟨i,a,r⟩ = fun n {
            filled_from ix r q e d {} {} {} {} (merge o (array_to_list ix s) (array_to_list jx t)) {} n };
          finished ix r q e d {} {} {} {} g {}
        } else {
          let n = ix.dist p1 (array_max s); let room = ix.dist q ix.last; show n ≤ room;
          use merge_nil o (array_to_list ix s); from_index ix ix s s {} q {} }
      } else {
        if jx.leq p2 (array_max t) {
          let m = jx.dist p2 (array_max t); let room = ix.dist q ix.last; show m ≤ room; from_index jx ix s t {} q {}
        } else { s } }
    } else { fail {} } }

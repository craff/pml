// Merge of two arrays in a new one, for all the types of indexes: they may be different for the two arrays. The
// elements of the result are the ones that lib/list_merge.pml gives.
include lib.bool
include lib.error
include lib.nat
include lib.nat_proofs
include lib.order
include lib.list
include lib.list_sorted
include lib.list_merge
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.array
include lib.index
include lib.array_blit
include lib.array_list
include lib.array_part
include lib.array_take
include lib.array_part_merge
include lib.array_par_merge
include lib.array_fill

//// The elements of an array ////////////////////////////////////////////////

// The list of lib/array_list.pml is the one of lib/array_take.pml.
val rec listed_taken : ∀i a, ∀ix∈indexes⟨i⟩, ∀t∈array⟨i,a⟩, ∀o, ∀k∈sized64⟨o⟩, ∀p∈i, ∀n∈uint64, fits⟨ix,t,p,k.int⟩ ⇒
    n ≡ k.int + 1u64 ⇒ k.int < n ⇒ region⟨ix,array_min t,array_max t,p,n⟩ ⇒
    listed ix t k p {} ≡ taken ix (array_min t) (array_max t) t p n {} = fun ix t k p n h1 e h2 h3 {
  let d = k.int; let lo = array_min t; let hi = array_max t; use fits_first ix t p d {}; use add_sub d 1u64;
  show ¬ n =? 0u64 using { use lt_pos d n {}; if n =? 0u64 { use eq_equal n 0u64 {}; use lt_not_leq64 d 0u64 {};
  use zero_leq64 d; ✂ } else { qed } };
  use region_rest ix lo hi p n {} {}; use taken_next ix lo hi t p n {} {}; let p' = ix.shift p 1u64;
  case k {
    0u64     → use eq_equal d 0u64 {}; use taken_none ix lo hi t p'; qed
    l + 1u64 →
      let b = d - 1u64; show l.int ≡ b; use fits_next ix t p d {} {}; use sub_add d 1u64; use before_leq b d {};
      use leq_refl64 b; use not_leq_lt b d {}; use listed_taken ix t l p' d {} {} {} {}; qed } }

type whole⟨ix:τ,t:τ,n:τ⟩ = { region : region⟨ix,array_min t,array_max t,array_min t,n + 1u64⟩
  ; list : array_to_list ix t ≡ taken ix (array_min t) (array_max t) t (array_min t) (n + 1u64) {} }
val whole_list : ∀i a, ∀ix∈indexes⟨i⟩, ∀t∈array⟨i,a⟩, ix.leq (array_min t) (array_max t) ⇒
    ix.dist (array_min t) (array_max t) < ix.dist (array_min t) (array_max t) + 1u64 ⇒
    whole⟨ix,t,ix.dist (array_min t) (array_max t)⟩ = fun ix t h1 h2 {
  let lo = array_min t; let hi = array_max t; let n = ix.dist lo hi; let m = n + 1u64; use fits_all ix t {};
  use add_sub n 1u64;
  use index_refl ix lo; use leq_refl64 n; 
  let h : fits⟨ix,t,lo,n⟩ = {}; let k = sized n; show k.int ≡ n;
  use listed_taken ix t k lo m {} {} {} {}; { region = {}, list = {} } }

//// The new array ///////////////////////////////////////////////////////////

// The first index of an array, or [q] if it is empty.
val first_index : ∀k a, indexes⟨k⟩ ⇒ array⟨k,a⟩ ⇒ k ⇒ k = fun kx t q {
  let p = array_min t; if kx.leq p (array_max t) { p } else { q } }
// An array with the first index [q] and the elements of the list [l].
type with_list⟨k,a,kx:τ,q:τ,l:τ⟩ = ∃u, u∈((array⟨k,a⟩ | first_index kx u q ≡ q) | array_to_list kx u ≡ l)
// The same when it is not empty, and its last index is [e].
type placed⟨k,a,kx:τ,q:τ,e:τ,l:τ⟩ = ∃u, u∈(((array⟨k,a⟩ | array_min u ≡ q) | array_max u ≡ e) | array_to_list kx u ≡ l)
// The array [r] has [d + 1] elements from the index [q].
val finished : ∀k a, ∀kx∈indexes⟨k⟩, ∀r∈array⟨k,any⟩, ∀q e∈k, ∀d∈uint64, has_bounds⟨r,q,e⟩ ⇒ kx.leq q e ⇒ kx.dist q e ≡ d ⇒
    fits⟨kx,r,q,d⟩ ⇒ filled⟨k,a,r⟩ ⇒ ∀l:τ, listed kx r (sized d) q {} ≡ l ⇒ placed⟨k,a,kx,q,e,l⟩ =
  fun kx r q e d h0 h1 h2 h3 g h4 { array_filled kx r {} g }
// Nothing is computed: the list is only in the proof.
val filled_from : ∀k a, ∀kx∈indexes⟨k⟩, ∀r∈array⟨k,any⟩, ∀q e∈k, ∀d∈uint64, has_bounds⟨r,q,e⟩ ⇒ kx.leq q e ⇒ kx.dist q e ≡ d ⇒
    fits⟨kx,r,q,d⟩ ⇒ ∀l∈list⟨a⟩, listed kx r (sized d) q {} ≡ l ⇒ filled⟨k,a,r⟩ =
  fun kx r q e d h0 h1 h2 h3 l h4 { filled_list kx r l {} }

type last_index⟨kx:τ,q:τ,e:τ,d:τ⟩ = {} | kx.leq q e | kx.dist q e ≡ d
val last_of : ∀k, ∀kx∈indexes⟨k⟩, ∀q∈k, ∀d∈uint64, d ≤ kx.dist q kx.last ⇒ last_index⟨kx,q,kx.shift q d,d⟩ = fun kx q d h {
  use kx.top q; let s = index_shift kx q kx.last d {} {}; use s.below; use s.dist; qed }

// The same elements from the index [q].
val from_index : ∀i k a, ∀ix∈indexes⟨i⟩, ∀kx∈indexes⟨k⟩, array⟨k,a⟩ ⇒ ∀t∈array⟨i,a⟩, ix.leq (array_min t) (array_max t) ⇒
    ∀q∈k, ix.dist (array_min t) (array_max t) ≤ kx.dist q kx.last ⇒
    placed⟨k,a,kx,q,kx.shift q (ix.dist (array_min t) (array_max t)),array_to_list ix t⟩ =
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
    if jx.leq (array_min t) (array_max t) {
      let d = (n + 1u64) + m; (n < room && m ≤ room - (n + 1u64)) && d < d + 1u64 } else { n ≤ room }
  } else { if jx.leq (array_min t) (array_max t) { m ≤ room } else { true } } }

val leq_before_max : ∀m e∈uint64, m < e ⇒ m < m + 1u64 = fun m e h { use next_index m e {}; qed }
type sum⟨n:τ,m:τ,room:τ,d:τ⟩ = { below : d ≤ room ; size : total⟨n + 1u64,m + 1u64,d + 1u64⟩ ; n_next : n < n + 1u64 ;
    m_next : m < m + 1u64
  ; pos : ¬ d + 1u64 =? 0u64 }
val sum_places : ∀n m room∈uint64, n < room ⇒ m ≤ room - (n + 1u64) ⇒ (n + 1u64) + m < ((n + 1u64) + m) + 1u64 ⇒
    sum⟨n,m,room,(n + 1u64) + m⟩ =
  fun n m room h1 h2 h3 {
    let c = n + 1u64; let d = c + m; let e = d + 1u64; use next_index n room {}; use shift_leq c room m {} {};
    use add_nat c m {}; use lt_pos d e {}; use to_nat_succ e {}; use add_sub d 1u64;
    use leq_add_l (to_nat c) (to_nat m); use leq_nat m d; use leq_lt_trans64 m d e {} {}; use leq_before_max m e {};
    use lt_pos m (m + 1u64) {}; use to_nat_succ (m + 1u64) {}; use add_sub m 1u64; use add_n_succ (to_nat c) (to_nat m);
    use to_nat_zero; use eq_nat e 0u64; { below = {}, size = {}, n_next = {}, m_next = {}, pos = {} } }

//// Merge ///////////////////////////////////////////////////////////////////

// The array of a part that is filled.
val part_listed : ∀i a, ∀ix∈indexes⟨i⟩, ∀q e∈i, ∀d∈uint64, ∀r∈between_part⟨i,a,q,e⟩, ix.leq q e ⇒ ix.dist q e ≡ d ⇒
    d < d + 1u64 ⇒
    fits⟨ix,part_array q e r,q,d⟩ ⇒ region⟨ix,q,e,q,d + 1u64⟩ ⇒
    listed ix (part_array q e r) (sized d) q {} ≡ taken ix q e r q (d + 1u64) {} = fun ix q e d r h1 h2 h3 h4 h5 {
  let i such that ix : indexes⟨i⟩; let u = part_array q e r; let n = d + 1u64; use bounds_array q e r;
  let k = sized d; use listed_taken ix u k q n {} {} {} {};
  let g : (∀x∈index⟨i,r⟩, array_get u x ≡ array_get r x) = fun x {
    use ix.bounds u x; use ix.bounds r x; use get_array q e r x; qed };
  use taken_equal ix q e q e u r g (sized n) q n {} {} {}; qed }
type result_part⟨ix:τ,q:τ,e:τ,d:τ⟩ = {} | ix.leq q e | ix.dist q e ≡ d | d < d + 1u64
val part_fits : ∀i a, ∀ix∈indexes⟨i⟩, ∀q e∈i, ∀d∈uint64, ∀r∈between_part⟨i,a,q,e⟩, result_part⟨ix,q,e,d⟩ ⇒
    {} | (ix.leq (array_min (part_array q e r)) q && ix.leq q (array_max (part_array q e r))) && d ≤ ix.dist q (array_max (part_array q e r))
       | d + 1u64 =? 0u64 || ((ix.leq q q && ix.leq q e) && (d + 1u64) - 1u64 ≤ ix.dist q e) = fun ix q e d r h {
  let u = part_array q e r; use bounds_array q e r; use index_refl ix q; use leq_refl64 d; use add_sub d 1u64; qed }
val part_filled : ∀i a, ∀ix∈indexes⟨i⟩, ∀q e∈i, ∀d∈uint64, ∀r∈between_part⟨i,any,q,e⟩, result_part⟨ix,q,e,d⟩ ⇒
    region⟨ix,q,e,q,d + 1u64⟩ ⇒ ∀l∈list⟨a⟩, taken ix q e r q (d + 1u64) {} ≡ l ⇒ filled⟨i,a,part_array q e r⟩ =
  fun ix q e d r h h1 l h2 {
    let u = part_array q e r; use bounds_array q e r; use part_fits ix q e d r {}; use part_listed ix q e d r {} {} {} {} {};
    filled_list ix u l {} }
val part_result : ∀i a, ∀ix∈indexes⟨i⟩, ∀q e∈i, ∀d∈uint64, ∀r∈between_part⟨i,any,q,e⟩, result_part⟨ix,q,e,d⟩ ⇒
    region⟨ix,q,e,q,d + 1u64⟩ ⇒ filled⟨i,a,part_array q e r⟩ ⇒ ∀l:τ, taken ix q e r q (d + 1u64) {} ≡ l ⇒
    placed⟨i,a,ix,q,e,l⟩ =
  fun ix q e d r h h1 g h2 {
    let u = part_array q e r; use bounds_array q e r; use part_fits ix q e d r {}; use part_listed ix q e d r {} {} {} {} {};
    finished ix u q e d {} {} {} {} g {} }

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
          let d = (n + 1u64) + m;
          show n < room; show m ≤ room - (n + 1u64); show d < d + 1u64;
          let h = sum_places n m room {} {} {}; use h.below; use h.size; use h.n_next; use h.m_next; use h.pos;
          let e = ix.shift q d; use last_of ix q d {}; let w1 = whole_list ix s {} {}; let w2 = whole_list jx t {} {};
          use w1.region; use w2.region; use w1.list; use w2.list; use add_sub d 1u64; let size = d + 1u64;
          let n1 = n + 1u64; let m1 = m + 1u64;
          let r0 = ix.new s q e; use new_bounds ix s q e {}; use full_region ix q e size {};
          let r = merge_part ix jx ix o s t q e r0 (sized size) n1 m1 p1 p2 q {} {} {} {};
          use merge_part_taken ix jx ix o s t q e r0 (sized size) n1 m1 p1 p2 q {} {} {} {};
          let g : filled⟨i,a,part_array q e r⟩ = fun x {
            part_filled ix q e d r {} {} (merge o (array_to_list ix s) (array_to_list jx t)) {} x };
          let u = part_result ix q e d r {} {} g {}; show first_index ix u q ≡ q; u
        } else {
          let n = ix.dist p1 (array_max s); let room = ix.dist q ix.last; show n ≤ room;
          use merge_nil o (array_to_list ix s); use last_of ix q n {}; let u = from_index ix ix s s {} q {}; show first_index ix u q ≡ q; u }
      } else {
        if jx.leq p2 (array_max t) {
          let m = jx.dist p2 (array_max t); let room = ix.dist q ix.last; show m ≤ room;
          let l = array_to_list jx t; show array_to_list ix s ≡ []; show merge o (array_to_list ix s) l ≡ l;
          use last_of ix q m {}; let u = from_index jx ix s t {} q {}; show first_index ix u q ≡ q; u
        } else { s } }
    } else { fail {} } }

// The last index of the result, when no array is empty.
val merge_last : ∀i j a b, indexes⟨i⟩ ⇒ indexes⟨j⟩ ⇒ array⟨i,a⟩ ⇒ array⟨j,b⟩ ⇒ i ⇒ i = fun ix jx s t q {
  ix.shift q ((ix.dist (array_min s) (array_max s) + 1u64) + jx.dist (array_min t) (array_max t)) }
// Two sorted arrays that are not empty, with at most 2^[tasks] tasks.
val merge_tasks : nat ⇒ ∀i j a, ∀ix∈indexes⟨i⟩, ∀jx∈indexes⟨j⟩, ∀o∈total_preorder⟨a⟩, ∀s∈array⟨i,a⟩, ∀t∈array⟨j,a⟩, ∀q∈i,
    ix.leq (array_min s) (array_max s) ⇒ jx.leq (array_min t) (array_max t) ⇒ merge_room ix jx s t q ⇒
    sorted o (array_to_list ix s) ⇒ sorted o (array_to_list jx t) ⇒
    placed⟨i,a,ix,q,merge_last ix jx s t q,merge o (array_to_list ix s) (array_to_list jx t)⟩ =
  fun tasks ix jx o s t q h1 h2 h3 i1 i2 {
    let i such that ix : indexes⟨i⟩; let a such that s : array⟨i,a⟩;
    let p1 = array_min s; let p2 = array_min t;
    let n = ix.dist p1 (array_max s); let m = jx.dist p2 (array_max t); let room = ix.dist q ix.last;
    let d = (n + 1u64) + m;
    show n < room; show m ≤ room - (n + 1u64); show d < d + 1u64;
    let h = sum_places n m room {} {} {}; use h.below; use h.size; use h.n_next; use h.m_next; use h.pos;
    let e = ix.shift q d; use last_of ix q d {}; let w1 = whole_list ix s {} {}; let w2 = whole_list jx t {} {};
    use w1.region; use w2.region; use w1.list; use w2.list; use add_sub d 1u64; let size = d + 1u64;
    let n1 = n + 1u64; let m1 = m + 1u64;
    let r0 = ix.new s q e; use new_bounds ix s q e {}; use full_region ix q e size {};
    let r = par_merge_part tasks ix jx ix o s t q e r0 n1 m1 p1 p2 size {} {} {} {};
    use par_merge_taken tasks ix jx ix o s t q e r0 n1 m1 p1 p2 size {} {} {} {} {} {};
    let g : filled⟨i,a,part_array q e r⟩ = fun x {
      part_filled ix q e d r {} {} (merge o (array_to_list ix s) (array_to_list jx t)) {} x };
    part_result ix q e d r {} {} g {}
  }
val merge_last_of : ∀i j a, ∀ix∈indexes⟨i⟩, ∀jx∈indexes⟨j⟩, ∀s∈array⟨i,a⟩, ∀t∈array⟨j,a⟩, ∀q∈i,
    ix.leq (array_min s) (array_max s) ⇒ jx.leq (array_min t) (array_max t) ⇒ merge_room ix jx s t q ⇒
    ix.leq q (merge_last ix jx s t q) = fun ix jx s t q h1 h2 h3 {
  let p1 = array_min s; let p2 = array_min t;
  let n = ix.dist p1 (array_max s); let m = jx.dist p2 (array_max t); let room = ix.dist q ix.last;
  let d = (n + 1u64) + m; show n < room; show m ≤ room - (n + 1u64); show d < d + 1u64;
  let h = sum_places n m room {} {} {}; use h.below; use last_of ix q d {}; qed }

// The same for sorted arrays, with at most 2^[tasks] tasks.
val array_par_merge : nat ⇒ ∀i j a, ∀ix∈indexes⟨i⟩, ∀jx∈indexes⟨j⟩, ∀o∈total_preorder⟨a⟩, ∀s∈array⟨i,a⟩, ∀t∈array⟨j,a⟩, ∀q∈i,
    sorted o (array_to_list ix s) ⇒ sorted o (array_to_list jx t) ⇒
    neg⟨¬ merge_room ix jx s t q⟩ → with_list⟨i,a,ix,q,merge o (array_to_list ix s) (array_to_list jx t)⟩ =
  fun tasks ix jx o s t q i1 i2 fail {
    let i such that ix : indexes⟨i⟩; let a such that s : array⟨i,a⟩;
    let p1 = array_min s; let p2 = array_min t;
    if merge_room ix jx s t q {
      if ix.leq p1 (array_max s) {
        if jx.leq p2 (array_max t) {
          use merge_last_of ix jx s t q {} {} {}; let u = merge_tasks tasks ix jx o s t q {} {} {} {} {}; show first_index ix u q ≡ q; u
        } else {
          let n = ix.dist p1 (array_max s); let room = ix.dist q ix.last; show n ≤ room;
          use merge_nil o (array_to_list ix s); use last_of ix q n {}; let u = from_index ix ix s s {} q {}; show first_index ix u q ≡ q; u }
      } else {
        if jx.leq p2 (array_max t) {
          let m = jx.dist p2 (array_max t); let room = ix.dist q ix.last; show m ≤ room;
          let l = array_to_list jx t; show array_to_list ix s ≡ []; show merge o (array_to_list ix s) l ≡ l;
          use last_of ix q m {}; let u = from_index jx ix s t {} q {}; show first_index ix u q ≡ q; u
        } else { s } }
    } else { fail {} } }

// Sort of an array with several tasks: each of them sorts its part with lib/array_stable_sort.pml, and then the results
// are merged two by two, also with several tasks.
include lib.bool
include lib.error
include lib.order
include lib.list
include lib.list_sorted
include lib.list_insert_sort
include lib.list_merge
include lib.nat
include lib.nat_proofs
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
include lib.array_sorted_merge
include lib.array_stable_sort
include lib.array_fill

//// The sort without tasks //////////////////////////////////////////////////

// The list of lib/array_stable_sort.pml is the one of lib/array_take.pml.
val rec elements_taken : ∀i a, ∀ix∈indexes⟨i⟩, ∀d∈a, ∀t∈array⟨i,a⟩, ∀n∈nat, ∀j c∈uint64, n ≡ to_nat c ⇒
    ix.leq (array_min t) (array_max t) ⇒ j ≤ ix.dist (array_min t) (array_max t) ⇒
    region⟨ix,array_min t,array_max t,ix.shift (array_min t) j,c⟩ ⇒
    elements ix d t j n ≡ taken ix (array_min t) (array_max t) t (ix.shift (array_min t) j) c {} =
  fun ix d t n j c h1 h2 h3 h4 {
    let lo = array_min t; let hi = array_max t; let z = ix.shift lo j;
    if c =? 0u64 {
      use eq_equal c 0u64 {}; use to_nat_zero; use taken_none ix lo hi t z; case n { 0 → qed | S[_] → ✂ }
    } else {
      use dec64 c {}; let b = c - 1u64; let l = to_nat b;
      case n {
        0    → ✂
        S[m] →
          use region_inside ix lo hi t z c {} {}; use region_rest ix lo hi z c {} {}; use taken_next ix lo hi t z c {} {};
          if b =? 0u64 {
            let z' = ix.shift z 1u64; use eq_equal b 0u64 {}; use to_nat_zero; use taken_none ix lo hi t z';
            let x = array_get t z; show at ix d t j ≡ x; show taken ix lo hi t z c {} ≡ x :: [];
            case m { 0 → qed | S[_] → ✂ }
          } else {
            let s = index_shift ix lo hi j {} {}; use s.below; use s.above; use s.dist;
            use index_apart ix z hi b {} {} {}; let g = index_step ix z hi {} {}; use g.code; use g.below; use g.above;
            let z' = ix.shift z 1u64; use index_trans ix lo z z' {} {}; use shift_dist ix lo z' {}; use dist_leq ix lo hi z' {} {};
            use ix.order lo z; use ix.order lo z'; use ix.diff lo z {}; use ix.diff lo z' {}; let u = ix.code lo; let v = ix.code z;
            show ix.dist lo z' ≡ j + 1u64 using {
              use sub_add v u; use add_comm j u; use add_assoc j 1u64 u; use add_comm 1u64 u; use add_assoc j u 1u64;
              use add_sub (j + 1u64) u; qed };
            use elements_taken ix d t m (j + 1u64) b {} {} {} {}; qed } } } }

// The result has the same indexes, and the sorted list.
type sorted_as⟨i,a,ix:τ,o:τ,t:τ⟩ = placed⟨i,a,ix,array_min t,array_max t,isort o (array_to_list ix t)⟩
val small_sort : ∀i a, ∀ix∈indexes⟨i⟩, ∀o∈total_preorder⟨a⟩, ∀t∈array⟨i,a⟩, ∀n∈uint64, n ≡ ix.dist (array_min t) (array_max t) ⇒
    ix.leq (array_min t) (array_max t) ⇒ n < n + 1u64 ⇒ n + 1u64 ≤ (n + 1u64) + (n + 1u64) ⇒ sorted_as⟨i,a,ix,o,t⟩ =
  fun ix o t n e h1 h2 h3 {
    let i such that ix : indexes⟨i⟩; let lo = array_min t; let hi = array_max t; use ix.bounds t lo; use index_refl ix lo;
    let d = array_get t lo; let r = sort_nonempty ix o t {} n {} {} {} d; let u = r.t; let c = n + 1u64; let l = to_nat c;
    let g : (∀k∈i, inside u k ≡ (ix.leq lo k && ix.leq k hi)) = fun k { use r.same k; use ix.bounds t k; qed };
    use find_bounds ix lo hi u g {}; let w = whole_list ix t {} {}; let w' = whole_list ix u {} {};
    use w.list; use w'.list; use w.region; use w'.region; use shift_zero ix lo hi {}; use zero_leq64 n;
    use elements_taken ix d t l 0u64 c {} {} {} {}; use elements_taken ix d u l 0u64 c {} {} {} {}; use r.list; u }

//// Parts of the array //////////////////////////////////////////////////////

// A new array with the [d + 1] elements from the index [p]. Its first index is [q].
val part_copy : ∀i a, ∀ix∈indexes⟨i⟩, ∀t∈array⟨i,a⟩, ∀p q∈i, ∀d∈uint64, fits⟨ix,t,p,d⟩ ⇒ d ≤ ix.dist q ix.last ⇒
    placed⟨i,a,ix,q,ix.shift q d,listed ix t (sized d) p {}⟩ = fun ix t p q d h1 h2 {
  let e = ix.shift q d; use last_of ix q d {}; use index_refl ix q; use leq_refl64 d;
  let r0 = ix.new t q e; use new_bounds ix t q e {};
  let r = blit ix ix r0 t (sized d) p q {} {}; use blit_bounds ix ix r0 t (sized d) p q {} {};
  use listed_blit ix ix r0 t (sized d) p q {} {};
  let i such that ix : indexes⟨i⟩; let a such that t : array⟨i,a⟩;
  let g : filled⟨i,a,r⟩ = fun n { filled_from ix r q e d {} {} {} {} (listed ix t (sized d) p {}) {} n };
  finished ix r q e d {} {} {} {} g {} }

// The sort uses twice the size of a part.
val most : uint64 = 9223372036854775807u64
val double_most : ∀n∈uint64, n ≤ most ⇒ n ≤ n + n = fun n h {
  let m = 9223372036854775807u64; let top = 18446744073709551615u64; show top - m ≡ m + 1u64;
  use leq_trans64 n m (m + 1u64) {} {}; use shift_leq m top n {} {}; use add_nat m n {}; use add_comm m n;
  use leq_add_l (to_nat m) (to_nat n); use leq_nat n (m + n); use add_no_carry n n m {} {};
  use leq_add_l (to_nat n) (to_nat n); use leq_nat n (n + n); qed }

//// Several tasks ///////////////////////////////////////////////////////////

// The [n] elements from the index [p], sorted in a new array whose first index is [q].
type sorted_part⟨i,a,ix:τ,o:τ,t:τ,p:τ,q:τ,n:τ⟩ =
  placed⟨i,a,ix,q,ix.shift q (n - 1u64),isort o (taken ix (array_min t) (array_max t) t p n {})⟩
val pred_less : ∀n∈uint64, ¬ n =? 0u64 ⇒ n - 1u64 < n = fun n h {
  let m = n - 1u64; use dec64 n {}; use lt_nat m n; let k = to_nat m; use leq_refl k; use leq_lt_succ k k {}; qed }
val sort_one : ∀i a, ∀ix∈indexes⟨i⟩, ∀o∈total_preorder⟨a⟩, ∀t∈array⟨i,a⟩, ∀p q∈i, ∀n∈uint64, ¬ n =? 0u64 ⇒ n ≤ most ⇒
    region⟨ix,array_min t,array_max t,p,n⟩ ⇒ n - 1u64 ≤ ix.dist q ix.last ⇒ sorted_part⟨i,a,ix,o,t,p,q,n⟩ =
  fun ix o t p q n h1 h2 h3 h4 {
    let m = n - 1u64; use sub_add n 1u64; use pred_less n {}; use double_most n {}; let e = ix.shift q m; use last_of ix q m {};
    let h : fits⟨ix,t,p,m⟩ = {}; let u = part_copy ix t p q m {} {}; let k = sized m; use listed_taken ix t k p n {} {} {} {};
    small_sort ix o u m {} {} {} {} }

// The sizes of the two halves, and the ones of their merge.
type half_sizes⟨n:τ,c:τ,room:τ⟩ = { c_pos : ¬ c =? 0u64 ; c_most : c ≤ most ; rest_pos : ¬ n - c =? 0u64 ; rest_most : n - c ≤ most
  ; less : c ≤ n ; c_room : c - 1u64 ≤ room ; rest_room : (n - c) - 1u64 ≤ room ; left : c - 1u64 < room
  ; right : (n - c) - 1u64 ≤ room - c ; sum : c + ((n - c) - 1u64) ≡ n - 1u64 }
val two_halves : ∀n room∈uint64, 1u64 < n ⇒ n ≤ most ⇒ n - 1u64 ≤ room ⇒ half_sizes⟨n,n / 2u64,room⟩ = fun n room h1 h2 h3 {
  let c = n / 2u64; let r = n - c; let m = n - 1u64; let b = c - 1u64; use half n {}; use lt_leq c n {}; use lt_pos 1u64 n {};
  show ¬ n =? 0u64 using { if n =? 0u64 { use eq_equal n 0u64 {}; use lt_not_leq64 0u64 n {}; use zero_leq64 n; ✂ } else { qed } };
  show ¬ c =? 0u64 using { if c =? 0u64 { use eq_equal c 0u64 {}; use lt_not_leq64 0u64 c {}; use zero_leq64 c; ✂ } else { qed } };
  show ¬ r =? 0u64 using { if r =? 0u64 { use sub_none n c {} {}; use lt_not_leq64 c n {}; use leq_refl64 n; ✂ } else { qed } };
  use sub_lt n c {} {}; use lt_leq r n {}; use leq_trans64 c n most {} {}; use leq_trans64 r n most {} {};
  use leq_pred64 c n {} {}; use leq_pred64 r n {} {}; use leq_trans64 b m room {} {}; use leq_trans64 (r - 1u64) m room {} {};
  use leq_before n c {} {}; use leq_trans64 c m room {} {}; use pred_less c {}; use lt_leq_trans64 b c room {} {};
  use sub_swap n c; use sub_mono c m room {} {}; use sub_add m c; use add_comm (m - c) c;
  { c_pos = {}, c_most = {}, rest_pos = {}, rest_most = {}, less = {}, c_room = {}, rest_room = {}, left = {}, right = {}, sum = {} } }

// The merge of two sorted parts.
val merge_parts : nat ⇒ ∀i a, ∀ix∈indexes⟨i⟩, ∀o∈total_preorder⟨a⟩, ∀t∈array⟨i,a⟩, ∀p q∈i, ∀n c∈uint64,
    region⟨ix,array_min t,array_max t,p,n⟩ ⇒ region⟨ix,array_min t,array_max t,p,c⟩ ⇒
    region⟨ix,array_min t,array_max t,ix.shift p c,n - c⟩ ⇒ half_sizes⟨n,c,ix.dist q ix.last⟩ ⇒ ¬ n =? 0u64 ⇒
    sorted_part⟨i,a,ix,o,t,p,q,c⟩ ⇒ sorted_part⟨i,a,ix,o,t,ix.shift p c,q,n - c⟩ ⇒ sorted_part⟨i,a,ix,o,t,p,q,n⟩ =
  fun tasks ix o t p q n c h1 h2 h3 h h4 u v {
    let lo = array_min t; let hi = array_max t; let room = ix.dist q ix.last; let r = n - c; let p' = ix.shift p c;
    use h.less; use h.c_room; use h.rest_room; use h.left; use h.right; use h.sum; let b = c - 1u64; let d = r - 1u64; let m = n - 1u64;
    use last_of ix q b {}; use last_of ix q d {}; use sub_add c 1u64; use sub_add n 1u64; use pred_less n {};
    let l1 = taken ix lo hi t p c {}; let l2 = taken ix lo hi t p' r {};
    use isort_sorts o l1; use isort_sorts o l2; use isort_app o l1 l2; use taken_split ix lo hi t (sized c) p c n {} {} {} {} {};
    show merge_room ix ix u v q; show merge_last ix ix u v q ≡ ix.shift q m;
    merge_tasks tasks ix ix o u v q {} {} {} {} {} }

// At most 2^[tasks] tasks.
val rec sort_tasks : nat ⇒ ∀i a, ∀ix∈indexes⟨i⟩, ∀o∈total_preorder⟨a⟩, ∀t∈array⟨i,a⟩, ∀p q∈i, ∀n∈uint64, ¬ n =? 0u64 ⇒ n ≤ most ⇒
    region⟨ix,array_min t,array_max t,p,n⟩ ⇒ n - 1u64 ≤ ix.dist q ix.last ⇒ sorted_part⟨i,a,ix,o,t,p,q,n⟩ =
  fun tasks ix o t p q n h1 h2 h3 h4 {
    case tasks {
      0        → sort_one ix o t p q n {} {} {} {}
      S[tasks] →
        if 1u64 < n {
          let lo = array_min t; let hi = array_max t; let room = ix.dist q ix.last; let c = n / 2u64; let r = n - c;
          let h = two_halves n room {} {} {}; let p' = ix.shift p c; use h.less;
          use region_less ix lo hi p c n {} {}; use region_after ix lo hi p c n {} {};
          let u = parallel { sort_tasks tasks ix o t p q c h.c_pos h.c_most {} h.c_room };
          let v = sort_tasks tasks ix o t p' q r h.rest_pos h.rest_most {} h.rest_room;
          let u = force u;
          merge_parts tasks ix o t p q n c {} {} {} h {} u v
        } else { sort_one ix o t p q n {} {} {} {} } } }

// The array is sorted by at most 2^[tasks] tasks. It fails if it has more than [most] elements, which cannot be in memory.
val is_small : ∀i a, indexes⟨i⟩ ⇒ array⟨i,a⟩ ⇒ bool = fun ix t {
  let d = ix.dist (array_min t) (array_max t); if ix.leq (array_min t) (array_max t) { d < most } else { true } }
val array_par_sort : nat ⇒ ∀i a, ∀ix∈indexes⟨i⟩, ∀o∈total_preorder⟨a⟩, ∀t∈array⟨i,a⟩, neg⟨¬ is_small ix t⟩ → sorted_as⟨i,a,ix,o,t⟩ =
  fun tasks ix o t fail {
    let lo = array_min t; let hi = array_max t;
    if is_small ix t {
      if ix.leq lo hi {
        let d = ix.dist lo hi; let n = d + 1u64; show d < most; use next_index d most {}; let w = whole_list ix t {} {};
        use w.list; use w.region; use add_sub d 1u64; use ix.top lo; use ix.top hi; use dist_leq ix lo ix.last hi {} {};
        use shift_dist ix lo hi {};
        show ¬ n =? 0u64 using { use lt_pos d n {}; if n =? 0u64 { use eq_equal n 0u64 {}; use lt_not_leq64 0u64 n {}; use zero_leq64 n; ✂ } else { qed } };
        sort_tasks tasks ix o t lo lo n {} {} {} {}
      } else { t }
    } else { fail {} } }

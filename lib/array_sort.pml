// The stable sort of OCaml for arrays: a merge sort.
include lib.bool
include lib.order
include lib.list
include lib.list_proofs
include lib.nat
include lib.nat_proofs
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.array
include lib.array_region
include lib.list_sorted
include lib.list_insert_sort
include lib.list_merge

include lib.array_merge
include lib.array_insert

//// Sort of a region ////////////////////////////////////////////////////////

val rec double : ∀m∈nat, m *ₙ 2 ≡ m +ₙ m =
  fun m { case m { Zero → qed | S[m] → use double m; use add_n_succ m m; qed } }
val add_cancel : ∀a b c∈nat, a +ₙ b ≡ a +ₙ c ⇒ b ≡ c =
  fun a b c h {
    use nat_add_comm a b; use nat_add_comm a c;
    use add_minus_same b a; use add_minus_same c a; qed }

type two_parts⟨len⟩ = ∃h:ι, h∈
  { l1  : uint64
  ; l2  : uint64
  ; r   : nat
  ; lt1 : h.l1 < len
  ; lt2 : h.l2 < len
  ; sum : to_nat len ≡ to_nat h.l1 +ₙ to_nat h.l2
  ; dif : to_nat h.l2 ≡ to_nat h.l1 +ₙ h.r }

val make_halves : ∀len l1 l2∈uint64, ∀r∈nat, l1 < len ⇒ l2 < len ⇒
    to_nat len ≡ to_nat l1 +ₙ to_nat l2 ⇒ to_nat l2 ≡ to_nat l1 +ₙ r ⇒ two_parts⟨len⟩ =
  fun len l1 l2 r h1 h2 h3 h4 {
    { l1 = l1, l2 = l2, r = r, lt1 = {}, lt2 = {}, sum = {}, dif = {} } }
val half_lt64 : ∀len∈uint64, 1u64 < len ⇒ len / 2u64 < len = fun len h { use half len {}; qed }
val rest_lt64 : ∀len∈uint64, 1u64 < len ⇒ len - len / 2u64 < len =
  fun len h { let l1 = len / 2u64; use half len {}; use lt_leq l1 len {}; use sub_lt len l1 {} {}; qed }
val half_sum : ∀len∈uint64, 1u64 < len ⇒ to_nat len ≡ to_nat (len / 2u64) +ₙ to_nat (len - len / 2u64) =
  fun len h { let l1 = len / 2u64; let l2 = len - l1; use half len {}; use lt_leq l1 len {};
    use sub_add len l1; use add_comm l1 l2; use add_nat l1 l2 {}; qed }
val half_dif : ∀len∈uint64, 1u64 < len ⇒
    to_nat (len - len / 2u64) ≡ to_nat (len / 2u64) +ₙ to_nat (len % 2u64) =
  fun len h {
    let l1 = len / 2u64; let l2 = len - l1; let r = to_nat (len % 2u64);
    use half_sum len {}; use div_mod_nat len 2u64; use to_nat_two;
    let n1 = to_nat l1; let n2 = to_nat l2; use double n1; use nat_add_assoc n1 n1 r;
    let c = n1 +ₙ r; add_cancel n1 n2 c {} }
val halves : ∀len∈uint64, 1u64 < len ⇒ two_parts⟨len⟩ =
  fun len h {
    use half_lt64 len {}; use rest_lt64 len {}; use half_sum len {}; use half_dif len {};
    let l1 = len / 2u64; let l2 = len - l1; let r = to_nat (len % 2u64);
    make_halves len l1 l2 r {} {} {} {}
  }

// The elements from [s] are sorted in the region that starts at [p]. The first region is
// used for the computation.
type sorted_in⟨a,o,d,t,s,p,n⟩ = ∃u,
  { t     : u∈array⟨uint64,a⟩
  ; same  : ∀q∈uint64, inside u q ≡ inside t q
  ; other : ∀q∈uint64, mem s n q ≡ false ⇒ mem p n q ≡ false ⇒ cell d u q ≡ cell d t q
  ; list  : slice d u p n ≡ isort o (slice d t s n) }

val within_part : ∀a, ∀t∈array⟨uint64,a⟩, ∀p x∈uint64, ∀n m k∈nat, n ≡ to_nat x ⇒
    k ≡ n +ₙ m ⇒ within⟨p,k,t⟩ ⇒ within⟨p + x,m,t⟩ =
  fun t p x n m k hn hk w i h { use after_nat n p x {}; use mem_right p n m i {}; w i {} }
val within_left : ∀a, ∀t∈array⟨uint64,a⟩, ∀p∈uint64, ∀n m k∈nat, k ≡ n +ₙ m ⇒ within⟨p,k,t⟩ ⇒
    within⟨p,n,t⟩ =
  fun t p n m k hk w i h { use mem_left p n m i {}; w i {} }
val within_same : ∀a, ∀t u∈array⟨uint64,a⟩, (∀q∈uint64, inside u q ≡ inside t q) ⇒
    ∀p∈uint64, ∀n∈nat, within⟨p,n,t⟩ ⇒ within⟨p,n,u⟩ =
  fun t u h p n w i hi { use h i; w i {} }

val not_right : ∀p x q∈uint64, ∀n m k∈nat, n ≡ to_nat x ⇒ k ≡ n +ₙ m ⇒ mem p k q ≡ false ⇒
    mem (p + x) m q ≡ false =
  fun p x q n m k hn hk h {
    use after_nat n p x {}; let r = p + x;
    if mem r m q { use mem_right p n m q {}; ✂ } else { qed } }

val rec sort_to : ∀a, ∀o∈total_preorder⟨a⟩, ∀d∈a, ∀t∈array⟨uint64,a⟩, ∀s p∈uint64,
    ∀z, ∀n∈nat^z, ∀len∈uint64, n ≡ to_nat len ⇒ within⟨s,n,t⟩ ⇒ within⟨p,n,t⟩ ⇒
    simple s n ⇒ simple p n ⇒ apart⟨s,n,p,n⟩ ⇒ sorted_in⟨a,o,d,t,s,p,n⟩ =
  fun o d t s p n len hn w1 w2 s1 s2 ap {
    if len ≤ 5u64 {
      use to_nat_zero;
      let u = insert_all o t s p 0 n 0u64 len len {} {} {} w1 w2;
      { t     = u
      , same  = fun q { insert_all_inside o t s p 0 n 0u64 len len {} {} {} w1 w2 q }
      , other = fun q h1 h2 { insert_all_other o d t s p 0 n 0u64 len len {} {} {} w1 w2 q {} }
      , list  = insert_all_slice o d [] t s p 0 n 0u64 len len {} {} {} w1 w2 {} ap {} }
    } else {
      use not_leq_lt 5u64 len {}; use leq_lt_trans64 1u64 5u64 len {} {};
      let h = halves len {}; let l1 = h.l1; let l2 = h.l2; let r = h.r;
      use h.lt1; use h.lt2; use h.sum; use h.dif;
      use lt_nat l1 len; use lt_nat l2 len;
      case n {
        Zero → use lt_pos l1 len {}; use to_nat_zero; use lt_nat 0u64 len; ✂
        S[m] →
          let n1 = size S[m] l1 {}; let n2 = size S[m] l2 {};
          use nat_add_comm n1 n2;
          use after_nat n1 s l1 {}; use after_nat n1 p l1 {}; use after_nat n2 s l2 {};
          use simple_left s n1 n2 {}; use simple_right s n1 n2 {}; use simple_right s n2 n1 {};
          use simple_right p n1 n2 {};
          let a1 : apart⟨s + l1,n2,p + l1,n2⟩ = fun i hi {
            use mem_right s n1 n2 i {}; use ap i {}; not_right p l1 i n1 n2 n {} {} {} };
          let a2 : apart⟨s,n1,s + l2,n1⟩ = fun i hi {
            use mem_left s n1 r i {}; apart_add s n2 n1 {} i {} };
          let a3 : apart⟨s + l2,n1,p,n⟩ = fun i hi { use mem_right s n2 n1 i {}; ap i {} };
          let r1 = sort_to o d t (s + l1) (p + l1) n2 l2 {}
            (within_part t s l1 n1 n2 n {} {} w1) (within_part t p l1 n1 n2 n {} {} w2) {} {}
            a1;
          let t1 = r1.t;
          let v1 = within_same t t1 r1.same s n w1; let v2 = within_same t t1 r1.same p n w2;
          let r2 = sort_to o d t1 s (s + l2) n1 l1 {}
            (within_left t1 s n1 n2 n {} v1) (within_part t1 s l2 n2 n1 n {} {} v1) {} {}
            a2;
          let t2 = r2.t;
          let u1 = within_same t1 t2 r2.same s n v1; let u2 = within_same t1 t2 r2.same p n v2;
          let x1 = within_part t2 s l2 n2 n1 n {} {} u1;
          let t3 = merge_in o t2 n1 n2 (s + l2) p l1 l2 {} {} x1 u2;
          let f1 : (∀i∈uint64, mem s n1 i ⇒ cell d t1 i ≡ cell d t i) = fun i hi {
            use apart_add s n1 n2 {} i {}; use mem_left s n1 n2 i {}; use ap i {};
            use not_right p l1 i n1 n2 n {} {} {}; r1.other i {} {} };
          use slice_equal d t1 t s n1 f1;
          let f2 : (∀i∈uint64, mem (p + l1) n2 i ⇒ cell d t2 i ≡ cell d t1 i) = fun i hi {
            use mem_right p n1 n2 i {}; use apart_not s p i n n ap {};
            use not_left s i n1 n2 n {} {}; use not_right s l2 i n2 n1 n {} {} {};
            r2.other i {} {} };
          use slice_equal d t2 t1 (p + l1) n2 f2;
          use r1.list; use r2.list;
          use merge_slice o d t2 n1 n2 (s + l2) p l1 l2 {} {} x1 u2 {} a3;
          let c1 = slice d t s n1; let c2 = slice d t (s + l1) n2;
          use isort_app o c1 c2; use slice_add d t s n1 n2;
          { t     = t3
          , same  = fun q {
              use r1.same q; use r2.same q;
              use merge_inside o t2 n1 n2 (s + l2) p l1 l2 {} {} x1 u2 q; qed }
          , other = fun q h1 h2 {
              use not_left s q n1 n2 n {} {}; use not_right s l1 q n1 n2 n {} {} {};
              use not_right s l2 q n2 n1 n {} {} {}; use not_right p l1 q n1 n2 n {} {} {};
              use r1.other q {} {}; use r2.other q {} {};
              use merge_other o d t2 n1 n2 (s + l2) p l1 l2 {} {} x1 u2 q {};
              show cell d t3 q ≡ cell d t2 q; show cell d t2 q ≡ cell d t1 q; show cell d t1 q ≡ cell d t q; qed }
          , list  = {} }
      }
    }
  }

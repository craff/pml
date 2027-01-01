// The same as lib/array_part_merge.pml for sorted arrays, with several tasks: each of them fills its part of the result.
include lib.bool
include lib.order
include lib.list
include lib.list_proofs
include lib.list_sorted
include lib.list_merge
include lib.nat
include lib.nat_proofs
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.array
include lib.index
include lib.array_part
include lib.array_take
include lib.array_part_merge

//// Where to cut ////////////////////////////////////////////////////////////

// How many of the [c] first elements of the result are in [s]? This is between [a] and [b]. It is not proved, but the
// result is verified: see [good_cut].
val rec #loop find_cut : ∀i j a, indexes⟨i⟩ ⇒ indexes⟨j⟩ ⇒ total_preorder⟨a⟩ ⇒ array⟨i,a⟩ ⇒ array⟨j,a⟩ ⇒ i ⇒ j ⇒ uint64 ⇒
    ∀w, sized64⟨w⟩ ⇒ uint64 ⇒ uint64 ⇒ uint64 = fun ix jx o s t p q c k a b {
  case k {
    0u64     → a
    k + 1u64 →
      if a < b {
        let e = a + (b - a) / 2u64; let x = ix.shift p e; let y = jx.shift q (c - e - 1u64);
        let first : bool = if inside s x { if inside t y { o.cmp (array_get s x) (array_get t y) } else { true } } else {
        false };
        if first { find_cut ix jx o s t p q c k (e + 1u64) b } else { find_cut ix jx o s t p q c k a e }
      } else { a } } }

// Is [x], if it exists, before the element of [t] at [q], if it exists? The same with the strict order.
val last_leq : ∀i j a, ∀ix∈indexes⟨i⟩, ∀jx∈indexes⟨j⟩, total_preorder⟨a⟩ ⇒ bool ⇒
    ∀s∈array⟨i,a⟩, ∀t∈array⟨j,a⟩, ∀p∈i, ∀n∈uint64, ∀q∈j, ∀m∈uint64,
    region⟨ix,array_min s,array_max s,p,n⟩ ⇒ region⟨jx,array_min t,array_max t,q,m⟩ ⇒
    bool = fun ix jx o strict s t p n q m h1 h2 {
  if n =? 0u64 || m =? 0u64 { true } else {
    use last_inside ix (array_min s) (array_max s) s p n {} {}; use region_inside jx (array_min t) (array_max t) t q m {} {};
    let x = array_get s (ix.shift p (n - 1u64)); let y = array_get t q;
    if strict { not (o.cmp y x) } else { o.cmp x y } } }
val last_leq_law : ∀i j a, ∀ix∈indexes⟨i⟩, ∀jx∈indexes⟨j⟩, ∀o∈total_preorder⟨a⟩, ∀strict∈bool, ∀s∈array⟨i,a⟩, ∀t∈array⟨j,a⟩, ∀p∈i, ∀n∈uint64, ∀q∈j, ∀m∈uint64,
    ∀h1∈region⟨ix,array_min s,array_max s,p,n⟩, ∀h2∈region⟨jx,array_min t,array_max t,q,m⟩,
    sorted o (taken ix (array_min s) (array_max s) s p n {}) ⇒ last_leq ix jx o strict s t p n q m h1 h2 ⇒
    (if strict { less_first o (taken ix (array_min s) (array_max s) s p n {}) (taken jx (array_min t) (array_max t) t q m {}) }
     else { before_first o (taken ix (array_min s) (array_max s) s p n {}) (taken jx (array_min t) (array_max t) t q m {}) }) =
  fun ix jx o strict s t p n q m h1 h2 h3 h {
    let ls = array_min s; let hs = array_max s; let lt = array_min t; let ht = array_max t;
    if m =? 0u64 { use eq_equal m 0u64 {}; use taken_none jx lt ht t q; if strict { qed } else { qed } } else {
      use region_inside jx lt ht t q m {} {}; use region_rest jx lt ht q m {} {}; use taken_next jx lt ht t q m {} {};
      let y = array_get t q;
      if n =? 0u64 { use eq_equal n 0u64 {}; use taken_none ix ls hs s p; if strict { qed } else { qed } } else {
        let d = n - 1u64; let z = ix.shift p d; use last_inside ix ls hs s p n {} {}; use leq_pred_self n {};
        use region_less ix ls hs p d n {} {}; use taken_last ix ls hs s p n {} {} {} {}; let x = array_get s z;
        let l = taken ix ls hs s p d {};
        if strict { show ¬ o.cmp y x; use last_less o l x y {} {}; qed } else { show o.cmp x y;
        use last_before o l x y {} {}; qed } } } }
close last_leq

//// Sizes ///////////////////////////////////////////////////////////////////

val rec minus_part : ∀a b∈nat, a ≤ₙ b ⇒ b ≡ a +ₙ (b -ₙ a) = fun a b h {
  case a { 0 → case b { 0 → qed | S[_] → qed } | S[a] → case b { 0 → ✂ | S[b] → use minus_part a b {}; qed } } }
val total_part : ∀a c∈uint64, a ≤ c ⇒ total⟨a,c - a,c⟩ = fun a c h {
  use leq_nat a c; use sub_nat c a {}; use minus_part (to_nat a) (to_nat c) {}; qed }
val rec cancel : ∀a b c∈nat, a +ₙ b ≡ a +ₙ c ⇒ b ≡ c = fun a b c h { case a { 0 → qed | S[a] →
  let u = a +ₙ b; let v = a +ₙ c; show S[u] ≡ S[v]; use cancel a b c {}; qed } }
val total_rest : ∀n m d a b c∈uint64, a ≤ n ⇒ b ≤ m ⇒ c ≤ d ⇒ total⟨n,m,d⟩ ⇒ total⟨a,b,c⟩ ⇒ total⟨n - a,m - b,d - c⟩ =
  fun n m d a b c h1 h2 h3 h4 h5 {
    use total_part a n {}; use total_part b m {}; use total_part c d {};
    let i = to_nat a; let j = to_nat b; let u = to_nat (n - a); let v = to_nat (m - b); let w = to_nat (d - c);
    use nat_add_assoc i u (j +ₙ v); use nat_add_assoc u j v; use nat_add_comm u j; use nat_add_assoc j u v;
    let x = u +ₙ v; use nat_add_assoc i j x; let k = i +ₙ j; use cancel k w x {}; qed }

// The same distance after a move.
val sub_both_add : ∀v u c∈uint64, v - (u + c) ≡ (v - u) - c = fun v u c {
  let y = (v - u) - c; use sub_add (v - u) c; use sub_add v u; use add_comm u c; use add_assoc y c u;
  use add_sub y (u + c); qed }

//// The two parts of the result /////////////////////////////////////////////

// The part from [lo] to [hi] has [d] elements: the first [c] ones are before the index [mid].
type halves⟨ix:τ,lo:τ,hi:τ,c:τ,d:τ,last:τ,mid:τ⟩ = { cuts : cuts⟨ix,lo,last,mid,hi⟩ ; left : ix.dist lo last ≡ c - 1u64
  ; right : ix.dist mid hi ≡ (d - c) - 1u64 ; size : ix.dist lo mid ≡ c }
val cut_at : ∀i, ∀ix∈indexes⟨i⟩, ∀lo hi∈i, ∀c d∈uint64, ix.leq lo hi ⇒ ix.dist lo hi ≡ d - 1u64 ⇒ ¬ c =? 0u64 ⇒ c ≤ d - 1u64 ⇒
    halves⟨ix,lo,hi,c,d,ix.shift lo (c - 1u64),ix.shift lo c⟩ = fun ix lo hi c d h1 h2 h3 h4 {
  let b = c - 1u64; let n = d - 1u64; let z = ix.shift lo b; let y = ix.shift lo c;
  use leq_pred_self c {}; use leq_trans64 b c n {} {};
  let s = index_shift ix lo hi b {} {}; use s.below; use s.above; use s.dist;
  let s' = index_shift ix lo hi c {} {}; use s'.below; use s'.above; use s'.dist;
  let u = ix.code lo; let v = ix.code hi; use ix.order lo hi; use ix.diff lo hi {}; use ix.move lo hi b {} {};
  use ix.move lo hi c {} {};
  show ¬ ix.leq y z using {
    if ix.leq y z { use dist_leq ix lo z y {} {}; use before_leq c c {}; use leq_refl64 c; ✂ } else { qed } };
  show ¬ ix.leq hi z using { if ix.leq hi z { use index_trans ix y hi z {} {}; ✂ } else { qed } };
  let g = index_step ix z hi {} {}; use g.code; let y' = ix.shift z 1u64; use sub_add c 1u64; use add_assoc u b 1u64;
  use ix.inj y' y {};
  use ix.order y hi; use ix.diff y hi {}; use sub_swap d c; use add_comm u c; let w = v - (u + c);
  show w ≡ n - c using { use sub_both_add v u c };
  { cuts = {}, left = {}, right = {}, size = {} } }

//// A cut that is verified //////////////////////////////////////////////

// The first part has [a] elements of [s] and [b] elements of [t].
val good_cut : ∀i j a, ∀ix∈indexes⟨i⟩, ∀jx∈indexes⟨j⟩, ∀o∈total_preorder⟨a⟩, ∀s∈array⟨i,a⟩, ∀t∈array⟨j,a⟩, ∀p∈i, ∀q∈j, ∀n m a b∈uint64,
    region⟨ix,array_min s,array_max s,p,n⟩ ⇒ region⟨jx,array_min t,array_max t,q,m⟩ ⇒
    bool = fun ix jx o s t p q n m a b h1 h2 {
  let ls = array_min s; let hs = array_max s; let lt = array_min t; let ht = array_max t;
  if a ≤ n && b ≤ m {
    use region_less ix ls hs p a n {} {}; use region_less jx lt ht q b m {} {};
    use region_after ix ls hs p a n {} {}; use region_after jx lt ht q b m {} {};
    let p' = ix.shift p a; let q' = jx.shift q b; let n' = n - a; let m' = m - b;
    if last_leq ix jx o false s t p a q' m' {} {} { last_leq jx ix o true t s q b p' n' {} {} } else { false }
  } else { false } }

val good_cut_sizes : ∀i j a, ∀ix∈indexes⟨i⟩, ∀jx∈indexes⟨j⟩, ∀o∈total_preorder⟨a⟩, ∀s∈array⟨i,a⟩, ∀t∈array⟨j,a⟩, ∀p∈i, ∀q∈j, ∀n m a b∈uint64,
    ∀h1∈region⟨ix,array_min s,array_max s,p,n⟩, ∀h2∈region⟨jx,array_min t,array_max t,q,m⟩,
    good_cut ix jx o s t p q n m a b h1 h2 ⇒ { a_less : a ≤ n ; b_less : b ≤ m } = fun ix jx o s t p q n m a b h1 h2 h {
  let ls = array_min s; let hs = array_max s; let lt = array_min t; let ht = array_max t;
  if a ≤ n && b ≤ m { { a_less = {}, b_less = {} } } else { ✂ } }

type cut_law⟨ix:τ,jx:τ,o:τ,s:τ,t:τ,p:τ,q:τ,n:τ,m:τ,a:τ,b:τ⟩ =
  { a_less : a ≤ n ; b_less : b ≤ m
  ; s1 : sorted o (taken ix (array_min s) (array_max s) s p a {}) ;
  s2 : sorted o (taken ix (array_min s) (array_max s) s (ix.shift p a) (n - a) {})
  ; t1 : sorted o (taken jx (array_min t) (array_max t) t q b {}) ;
  t2 : sorted o (taken jx (array_min t) (array_max t) t (jx.shift q b) (m - b) {})
  ; lists : merge o (taken ix (array_min s) (array_max s) s p n {}) (taken jx (array_min t) (array_max t) t q m {})
          ≡ merge o (taken ix (array_min s) (array_max s) s p a {}) (taken jx (array_min t) (array_max t) t q b {})
            @ merge o (taken ix (array_min s) (array_max s) s (ix.shift p a) (n - a) {}) (taken jx (array_min t) (array_max t) t (jx.shift q b) (m - b) {}) }
val good_cut_law : ∀i j a, ∀ix∈indexes⟨i⟩, ∀jx∈indexes⟨j⟩, ∀o∈total_preorder⟨a⟩, ∀s∈array⟨i,a⟩, ∀t∈array⟨j,a⟩, ∀p∈i, ∀q∈j, ∀n m a b∈uint64,
    ∀h1∈region⟨ix,array_min s,array_max s,p,n⟩, ∀h2∈region⟨jx,array_min t,array_max t,q,m⟩,
    sorted o (taken ix (array_min s) (array_max s) s p n {}) ⇒ sorted o (taken jx (array_min t) (array_max t) t q m {}) ⇒
    good_cut ix jx o s t p q n m a b h1 h2 ⇒ cut_law⟨ix,jx,o,s,t,p,q,n,m,a,b⟩ = fun ix jx o s t p q n m a b h1 h2 h3 h4 h {
  let ls = array_min s; let hs = array_max s; let lt = array_min t; let ht = array_max t;
  if a ≤ n && b ≤ m {
    use region_less ix ls hs p a n {} {}; use region_less jx lt ht q b m {} {};
    use region_after ix ls hs p a n {} {}; use region_after jx lt ht q b m {} {};
    let p' = ix.shift p a; let q' = jx.shift q b; let n' = n - a; let m' = m - b;
    if last_leq ix jx o false s t p a q' m' {} {} { if last_leq jx ix o true t s q b p' n' {} {} {
      use taken_split ix ls hs s (sized a) p a n {} {} {} {} {}; use taken_split jx lt ht t (sized b) q b m {} {} {} {} {};
      let l1 = taken ix ls hs s p a {}; let l1' = taken ix ls hs s p' n' {};
      let l2 = taken jx lt ht t q b {}; let l2' = taken jx lt ht t q' m' {};
      use sorted_prefix o l1 l1' {}; use sorted_suffix o l1 l1' {}; use sorted_prefix o l2 l2' {};
      use sorted_suffix o l2 l2' {};
      use last_leq_law ix jx o false s t p a q' m' {} {} {} {}; use last_leq_law jx ix o true t s q b p' n' {} {} {} {};
      use merge_app o l1 l1' l2 l2' {} {};
      { a_less = {}, b_less = {}, s1 = {}, s2 = {}, t1 = {}, t2 = {}, lists = {} }
    } else { ✂ } } else { ✂ }
  } else { ✂ } }
close good_cut

//// Several tasks ///////////////////////////////////////////////////////////

// The part has [d] elements, and it is not empty.
type full⟨kx:τ,lo:τ,hi:τ,d:τ⟩ = {} | kx.leq lo hi | kx.dist lo hi ≡ d - 1u64 | (d =? 0u64) ≡ false
val full_region : ∀k, ∀kx∈indexes⟨k⟩, ∀lo hi∈k, ∀d∈uint64, full⟨kx,lo,hi,d⟩ ⇒ region⟨kx,lo,hi,lo,d⟩ = fun kx lo hi d h {
  let e = d - 1u64; use index_refl kx lo; use leq_refl64 e; qed }
val full_less : ∀c d∈uint64, ¬ c =? 0u64 ⇒ c ≤ d - 1u64 ⇒ ¬ d - c =? 0u64 = fun c d h1 h2 {
  if d - c =? 0u64 {
    let z = d - c; use eq_equal z 0u64 {}; use sub_add d c; use add_comm 0u64 c; use add_zero c; show d ≡ c;
    use before_leq c c {}; use leq_refl64 c; ✂ } else { qed } }
val leq_before_next : ∀c d∈uint64, ¬ d =? 0u64 ⇒ c ≤ d - 1u64 ⇒ c ≤ d = fun c d h1 h2 {
  use leq_pred_self d {}; leq_trans64 c (d - 1u64) d {} {} }


// What the two tasks need to know.
type split⟨ix:τ,jx:τ,kx:τ,s:τ,t:τ,lo:τ,hi:τ,n:τ,m:τ,p:τ,q:τ,d:τ,a:τ,b:τ,c:τ,last:τ,mid:τ⟩ =
  { s1 : region⟨ix,array_min s,array_max s,p,a⟩ ; s2 : region⟨ix,array_min s,array_max s,ix.shift p a,n - a⟩
  ; t1 : region⟨jx,array_min t,array_max t,q,b⟩ ; t2 : region⟨jx,array_min t,array_max t,jx.shift q b,m - b⟩
  ; cuts : cuts⟨kx,lo,last,mid,hi⟩ ; bytes : kx.dist lo mid % 8u64 =? 0u64
  ; r1 : full⟨kx,lo,last,c⟩ ; r2 : full⟨kx,mid,hi,d - c⟩ ; n1 : total⟨a,b,c⟩ ; n2 : total⟨n - a,m - b,d - c⟩ }
val split_at : ∀i j k a, ∀ix∈indexes⟨i⟩, ∀jx∈indexes⟨j⟩, ∀kx∈indexes⟨k⟩, ∀o∈total_preorder⟨a⟩,
    ∀s∈array⟨i,a⟩, ∀t∈array⟨j,a⟩, ∀lo hi∈k, ∀n m∈uint64, ∀p∈i, ∀q∈j, ∀d a c∈uint64,
    ∀h1∈region⟨ix,array_min s,array_max s,p,n⟩, ∀h2∈region⟨jx,array_min t,array_max t,q,m⟩, full⟨kx,lo,hi,d⟩ ⇒ total⟨n,m,d⟩ ⇒
    good_cut ix jx o s t p q n m a (c - a) h1 h2 ⇒ ¬ c =? 0u64 ⇒ c ≤ d - 1u64 ⇒ c % 8u64 =? 0u64 ⇒ a ≤ c ⇒
    split⟨ix,jx,kx,s,t,lo,hi,n,m,p,q,d,a,c - a,c,kx.shift lo (c - 1u64),kx.shift lo c⟩ =
  fun ix jx kx o s t lo hi n m p q d a c h1 h2 h3 h h4 h5 h6 h7 h8 {
    let ls = array_min s; let hs = array_max s; let lt = array_min t; let ht = array_max t; let b = c - a;
    let g = good_cut_sizes ix jx o s t p q n m a b {} {} {}; use g.a_less; use g.b_less;
    use full_less c d {} {}; let h = cut_at kx lo hi c d {} {} {} {}; use h.cuts; use h.left; use h.right; use h.size;
    use total_part a c {}; use leq_before_next c d {} {};
    { s1 = region_less ix ls hs p a n {} {}, s2 = region_after ix ls hs p a n {} {}, t1 = region_less jx lt ht q b m {} {}
    , t2 = region_after jx lt ht q b m {} {}, cuts = {}, bytes = {}, r1 = {}, r2 = {}, n1 = total_part a c {}
    , n2 = total_rest n m d a b c {} {} {} {} {} } }

// The number of elements for the first task, and how many of them are in [s].
val first_size : uint64 ⇒ uint64 = fun d { d / 16u64 * 8u64 }
val first_cut : ∀i j a, indexes⟨i⟩ ⇒ indexes⟨j⟩ ⇒ total_preorder⟨a⟩ ⇒ array⟨i,a⟩ ⇒ array⟨j,a⟩ ⇒ i ⇒ j ⇒ uint64 ⇒ uint64 ⇒
    uint64 ⇒ uint64 =
  fun ix jx o s t p q n m c {
    find_cut ix jx o s t p q c (sized 64u64) (if c ≤ m { 0u64 } else { c - m }) (if c ≤ n { c } else { n }) }
val can_cut : ∀i j a, ∀ix∈indexes⟨i⟩, ∀jx∈indexes⟨j⟩, total_preorder⟨a⟩ ⇒
    ∀s∈array⟨i,a⟩, ∀t∈array⟨j,a⟩, ∀n m∈uint64, ∀p∈i, ∀q∈j,
    uint64 ⇒ uint64 ⇒ uint64 ⇒ region⟨ix,array_min s,array_max s,p,n⟩ ⇒ region⟨jx,array_min t,array_max t,q,m⟩ ⇒
    bool = fun ix jx o s t n m p q d a c h1 h2 {
  if c =? 0u64 { false } else { if c ≤ d - 1u64 { if c % 8u64 =? 0u64 { if a ≤ c {
    good_cut ix jx o s t p q n m a (c - a) {} {} } else { false } } else { false } } else { false } } }
val split_cut : ∀i j k a, ∀ix∈indexes⟨i⟩, ∀jx∈indexes⟨j⟩, ∀kx∈indexes⟨k⟩, ∀o∈total_preorder⟨a⟩,
    ∀s∈array⟨i,a⟩, ∀t∈array⟨j,a⟩, ∀lo hi∈k, ∀n m∈uint64, ∀p∈i, ∀q∈j, ∀d a c∈uint64,
    ∀h1∈region⟨ix,array_min s,array_max s,p,n⟩, ∀h2∈region⟨jx,array_min t,array_max t,q,m⟩, full⟨kx,lo,hi,d⟩ ⇒ total⟨n,m,d⟩ ⇒
    can_cut ix jx o s t n m p q d a c h1 h2 ⇒
    split⟨ix,jx,kx,s,t,lo,hi,n,m,p,q,d,a,c - a,c,kx.shift lo (c - 1u64),kx.shift lo c⟩ =
  fun ix jx kx o s t lo hi n m p q d a c h1 h2 h3 h h4 {
    if c =? 0u64 { ✂ } else { if c ≤ d - 1u64 { if c % 8u64 =? 0u64 { if a ≤ c {
      split_at ix jx kx o s t lo hi n m p q d a c {} {} {} {} {} {} {} {} {} } else { ✂ } } else { ✂ } } else { ✂ } } }
val can_cut_size : ∀i j a, ∀ix∈indexes⟨i⟩, ∀jx∈indexes⟨j⟩, ∀o∈total_preorder⟨a⟩, ∀s∈array⟨i,a⟩, ∀t∈array⟨j,a⟩, ∀n m∈uint64, ∀p∈i, ∀q∈j,
    ∀d a c∈uint64, ∀h1∈region⟨ix,array_min s,array_max s,p,n⟩, ∀h2∈region⟨jx,array_min t,array_max t,q,m⟩,
    can_cut ix jx o s t n m p q d a c h1 h2 ⇒ c ≤ d - 1u64 = fun ix jx o s t n m p q d a c h1 h2 h {
  if c =? 0u64 { ✂ } else { if c ≤ d - 1u64 { qed } else { ✂ } } }
val can_cut_law : ∀i j a, ∀ix∈indexes⟨i⟩, ∀jx∈indexes⟨j⟩, ∀o∈total_preorder⟨a⟩, ∀s∈array⟨i,a⟩, ∀t∈array⟨j,a⟩, ∀n m∈uint64, ∀p∈i, ∀q∈j,
    ∀d a c∈uint64, ∀h1∈region⟨ix,array_min s,array_max s,p,n⟩, ∀h2∈region⟨jx,array_min t,array_max t,q,m⟩,
    sorted o (taken ix (array_min s) (array_max s) s p n {}) ⇒ sorted o (taken jx (array_min t) (array_max t) t q m {}) ⇒
    can_cut ix jx o s t n m p q d a c h1 h2 ⇒
    cut_law⟨ix,jx,o,s,t,p,q,n,m,a,c - a⟩ = fun ix jx o s t n m p q d a c h1 h2 h3 h4 h {
  if c =? 0u64 { ✂ } else { if c ≤ d - 1u64 { if c % 8u64 =? 0u64 { if a ≤ c {
    good_cut_law ix jx o s t p q n m a (c - a) {} {} {} {} {} } else { ✂ } } else { ✂ } } else { ✂ } } }
close can_cut first_cut first_size

// The same as [merge_part] with at most 2^[tasks] tasks.
val rec par_merge_part : nat ⇒ ∀i j k a, ∀ix∈indexes⟨i⟩, ∀jx∈indexes⟨j⟩, ∀kx∈indexes⟨k⟩, ∀o∈total_preorder⟨a⟩,
    ∀s∈array⟨i,a⟩, ∀t∈array⟨j,a⟩, ∀lo hi∈k, ∀r∈between_part⟨k,any,lo,hi⟩, ∀n m∈uint64, ∀p∈i, ∀q∈j, ∀d∈uint64,
    region⟨ix,array_min s,array_max s,p,n⟩ ⇒ region⟨jx,array_min t,array_max t,q,m⟩ ⇒ full⟨kx,lo,hi,d⟩ ⇒ total⟨n,m,d⟩ ⇒
    between_part⟨k,any,lo,hi⟩ = fun tasks ix jx kx o s t lo hi r n m p q d h1 h2 h3 h {
    use full_region kx lo hi d {};
    case tasks {
      0        → merge_part ix jx kx o s t lo hi r (sized d) n m p q lo {} {} {} {}
      S[tasks] →
        let c = first_size d; let a = first_cut ix jx o s t p q n m c;
        if can_cut ix jx o s t n m p q d a c {} {} {
          let h = split_cut ix jx kx o s t lo hi n m p q d a c {} {} {} {} {}; let b = c - a;
          let last = kx.shift lo (c - 1u64); let mid = kx.shift lo c; let e = d - c; use h.cuts; use h.bytes;
          let r1 = part_left kx lo last mid hi r {} Any[{}]; let r2 = part_right kx lo last mid hi r {} Any[{}];
          let p' = ix.shift p a; let q' = jx.shift q b; let n' = n - a; let m' = m - b;
          let r1 = parallel { par_merge_part tasks ix jx kx o s t lo last r1 a b p q c h.s1 h.t1 h.r1 h.n1 };
          let r2 = par_merge_part tasks ix jx kx o s t mid hi r2 n' m' p' q' e h.s2 h.t2 h.r2 h.n2;
          let r1 = force r1;
          part_join kx lo last mid hi r1 r2 {}
        } else { merge_part ix jx kx o s t lo hi r (sized d) n m p q lo {} {} {} {} } } }

//// Laws of the tasks ///////////////////////////////////////////////////////

// The list of two parts that are joined.
val join_taken : ∀k a, ∀kx∈indexes⟨k⟩, ∀lo hi∈k, ∀c d∈uint64, full⟨kx,lo,hi,d⟩ ⇒ c ≤ d ⇒ ∀last∈k,
    ∀r1∈between_part⟨k,a,lo,last⟩, ∀r2∈between_part⟨k,a,kx.shift lo c,hi⟩, cuts⟨kx,lo,last,kx.shift lo c,hi⟩ ⇒
    full⟨kx,lo,last,c⟩ ⇒ full⟨kx,kx.shift lo c,hi,d - c⟩ ⇒
    taken kx lo hi (part_join kx lo last (kx.shift lo c) hi r1 r2 {}) lo d {}
      ≡ taken kx lo last r1 lo c {} @ taken kx (kx.shift lo c) hi r2 (kx.shift lo c) (d - c) {} =
  fun kx lo hi c d h0 h1 last r1 r2 h h2 h3 {
    let mid = kx.shift lo c; let e = d - c; let u = part_join kx lo last mid hi r1 r2 {};
    use cut_meets kx lo last mid hi r1 r2 {}; use join_bounds lo mid hi r1 r2 {} {};
    use full_region kx lo hi d {}; use full_region kx lo last c {}; use full_region kx mid hi e {};
    use region_less kx lo hi lo c d {} {}; use region_after kx lo hi lo c d {} {};
    use taken_split kx lo hi u (sized c) lo c d {} {} {} {} {};
    let k such that kx : indexes⟨k⟩;
    let g1 : (∀x∈index⟨k,r1⟩, array_get u x ≡ array_get r1 x) = fun x { get_join_left lo mid hi r1 r2 {} x };
    let g2 : (∀x∈index⟨k,r2⟩, array_get u x ≡ array_get r2 x) = fun x { get_join_right lo mid hi r1 r2 {} x };
    use taken_equal kx lo hi lo last u r1 g1 (sized c) lo c {} {} {};
    use taken_equal kx lo hi mid hi u r2 g2 (sized e) mid e {} {} {}; qed }

// The elements of the result.
val rec par_merge_taken : ∀tasks∈nat, ∀i j k a, ∀ix∈indexes⟨i⟩, ∀jx∈indexes⟨j⟩, ∀kx∈indexes⟨k⟩, ∀o∈total_preorder⟨a⟩,
    ∀s∈array⟨i,a⟩, ∀t∈array⟨j,a⟩, ∀lo hi∈k, ∀r∈between_part⟨k,any,lo,hi⟩, ∀n m∈uint64, ∀p∈i, ∀q∈j, ∀d∈uint64,
    region⟨ix,array_min s,array_max s,p,n⟩ ⇒ region⟨jx,array_min t,array_max t,q,m⟩ ⇒ full⟨kx,lo,hi,d⟩ ⇒ total⟨n,m,d⟩ ⇒
    sorted o (taken ix (array_min s) (array_max s) s p n {}) ⇒ sorted o (taken jx (array_min t) (array_max t) t q m {}) ⇒
    taken kx lo hi (par_merge_part tasks ix jx kx o s t lo hi r n m p q d {} {} {} {}) lo d {}
      ≡ merge o (taken ix (array_min s) (array_max s) s p n {}) (taken jx (array_min t) (array_max t) t q m {}) =
  fun tasks ix jx kx o s t lo hi r n m p q d h1 h2 h3 h i1 i2 {
    use full_region kx lo hi d {}; let all = sized d;
    case tasks {
      0        → use merge_part_taken ix jx kx o s t lo hi r all n m p q lo {} {} {} {}; qed
      S[tasks] →
        let c = first_size d; let a = first_cut ix jx o s t p q n m c;
        if can_cut ix jx o s t n m p q d a c {} {} {
          let h = split_cut ix jx kx o s t lo hi n m p q d a c {} {} {} {} {}; let b = c - a;
          let last = kx.shift lo (c - 1u64); let mid = kx.shift lo c; let e = d - c; use h.cuts; use h.bytes;
          let r1 = part_left kx lo last mid hi r {} Any[{}]; let r2 = part_right kx lo last mid hi r {} Any[{}];
          let p' = ix.shift p a; let q' = jx.shift q b; let n' = n - a; let m' = m - b;
          use h.s1; use h.s2; use h.t1; use h.t2; use h.r1; use h.r2; use h.n1; use h.n2;
          let g = can_cut_law ix jx o s t n m p q d a c {} {} {} {} {}; use g.s1; use g.s2; use g.t1; use g.t2; use g.lists;
          use par_merge_taken tasks ix jx kx o s t lo last r1 a b p q c {} {} {} {} {} {};
          use par_merge_taken tasks ix jx kx o s t mid hi r2 n' m' p' q' e {} {} {} {} {} {};
          let r1 = par_merge_part tasks ix jx kx o s t lo last r1 a b p q c {} {} {} {};
          let r2 = par_merge_part tasks ix jx kx o s t mid hi r2 n' m' p' q' e {} {} {} {};
          use can_cut_size ix jx o s t n m p q d a c {} {} {}; use leq_before_next c d {} {};
          use join_taken kx lo hi c d {} {} last r1 r2 {} {} {}; qed
        } else { use merge_part_taken ix jx kx o s t lo hi r all n m p q lo {} {} {} {}; qed } } }

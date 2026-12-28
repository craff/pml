// The stable sort of OCaml for arrays, with any type of indexes.
include lib.bool
include lib.order
include lib.list
include lib.list_sorted
include lib.list_insert_sort
include lib.nat
include lib.nat_proofs
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.array
include lib.index
include lib.array_region
include lib.array_merge
include lib.array_sort

//// The elements of an array, as a list /////////////////////////////////////

// The element number [j].
val at : ∀i a, indexes⟨i⟩ ⇒ a ⇒ array⟨i,a⟩ ⇒ uint64 ⇒ a = fun ix d t j {
  let k = ix.shift (array_min t) j; if inside t k { array_get t k } else { d } }
// The [n] elements from the number [j].
val rec elements : ∀i a, indexes⟨i⟩ ⇒ a ⇒ array⟨i,a⟩ ⇒ uint64 ⇒ nat ⇒ list⟨a⟩ = fun ix d t j n {
  case n { Zero → [] | S[n] → at ix d t j :: elements ix d t (j + 1u64) n } }

val rec elements_slice : ∀i a, ∀ix∈indexes⟨i⟩, ∀d∈a, ∀t∈array⟨i,a⟩, ∀u∈array⟨uint64,a⟩,
    ∀p j∈uint64, ∀n∈nat, (∀q∈uint64, mem j n q ⇒ at ix d t q ≡ cell d u (p + q)) ⇒
    elements ix d t j n ≡ slice d u (p + j) n =
  fun ix d t u p j n h {
    case n {
      Zero → qed
      S[n] → use mem_first j n; use h j {}; use add_assoc p j 1u64;
             let h' : (∀q∈uint64, mem (j + 1u64) n q ⇒ at ix d t q ≡ cell d u (p + q)) =
               fun q hq { use mem_next j q n {}; h q {} };
             use elements_slice ix d t u p (j + 1u64) n h'; qed
    }
  }

//// Distances ///////////////////////////////////////////////////////////////

val index_at : ∀i a, ∀ix∈indexes⟨i⟩, ∀t∈array⟨i,a⟩, ix.leq (array_min t) (array_max t) ⇒
    ∀j∈uint64, j ≤ ix.dist (array_min t) (array_max t) ⇒ inside t (ix.shift (array_min t) j) =
  fun ix t h j hj {
    let lo = array_min t; let hi = array_max t; let k = ix.shift lo j;
    let a = ix.code lo; let b = ix.code hi;
    use ix.order lo hi; use ix.diff lo hi {}; use ix.move lo hi j {} {};
    use shift_leq a b j {} {};
    use ix.order lo k; use ix.order k hi; use ix.bounds t k; qed }

// The distance to the index number [j].
val dist_shift : ∀i, ∀ix∈indexes⟨i⟩, ∀x y∈i, ix.leq x y ⇒ ∀j∈uint64, j ≤ ix.dist x y ⇒
    ix.dist x (ix.shift x j) ≡ j =
  fun ix x y h j hj {
    let k = ix.shift x j; let a = ix.code x; let b = ix.code y;
    use ix.order x y; use ix.diff x y {}; use ix.move x y j {} {}; use shift_leq a b j {} {};
    use ix.diff x k {}; use add_comm a j; use add_sub j a; qed }

val rec minus_mono : ∀m n k∈nat, m ≤ₙ n ⇒ (m -ₙ k) ≤ₙ (n -ₙ k) =
  fun m n k h {
    case k {
      Zero → case m { Zero → case n { Zero → qed | S[_] → qed }
                    | S[_] → case n { Zero → ✂ | S[_] → qed } }
      S[k] → case m { Zero → let l = n -ₙ S[k]; use zero_leq l; qed
                    | S[m] → case n { Zero → ✂ | S[n] → use minus_mono m n k {}; qed } }
    }
  }
val sub_mono : ∀a x y∈uint64, a ≤ x ⇒ x ≤ y ⇒ x - a ≤ y - a =
  fun a x y h1 h2 {
    use leq_trans64 a x y {} {}; use sub_nat x a {}; use sub_nat y a {};
    use leq_nat x y; use leq_nat (x - a) (y - a);
    use minus_mono (to_nat x) (to_nat y) (to_nat a) {}; qed }
val dist_leq : ∀i, ∀ix∈indexes⟨i⟩, ∀x y k∈i, ix.leq x k ⇒ ix.leq k y ⇒
    ix.dist x k ≤ ix.dist x y =
  fun ix x y k h1 h2 {
    use index_trans ix x k y {} {};
    use ix.order x k; use ix.order k y; use ix.order x y; use ix.diff x k {}; use ix.diff x y {};
    sub_mono (ix.code x) (ix.code k) (ix.code y) {} {} }

// The bounds of a new array.
type range⟨ix,i,lo,hi⟩ = ∃k, k∈((i | ix.leq lo k) | ix.leq k hi)
val init_min : ∀i a, ∀ix∈indexes⟨i⟩, ∀lo hi∈i, ∀f∈(range⟨ix,i,lo,hi⟩ ⇒ a), ix.leq lo hi ⇒
    array_min (ix.init lo hi f) ≡ lo =
  fun ix lo hi f h {
    let u = ix.init lo hi f; let m = array_min u; let l = array_max u;
    use index_refl ix lo; use ix.inside_init lo hi f lo; use ix.bounds u lo;
    if ix.leq m lo { if ix.leq lo l {
      use index_trans ix m lo l {} {}; use index_refl ix m; use ix.bounds u m;
      use ix.inside_init lo hi f m;
      if ix.leq lo m { index_anti ix m lo {} {} } else { ✂ }
    } else { ✂ } } else { ✂ } }

val next_lt : ∀x y∈uint64, x < y + 1u64 ⇒ y < y + 1u64 ⇒ x ≤ y =
  fun x y h1 h2 {
    if x ≤ y { qed } else { let z = y + 1u64;
      use lt_not_leq64 x z {}; use next_leq y x {} {}; ✂ } }

//// The sort ////////////////////////////////////////////////////////////////

val region_all : ∀a, ∀b∈array⟨uint64,a⟩, ∀m∈uint64, (∀q∈uint64, q < m ⇒ inside b q) ⇒
    ∀n∈nat, ∀p∈uint64, to_nat p +ₙ n ≤ₙ to_nat m ⇒ within⟨p,n,b⟩ =
  fun b m h n p hn i hi { use mem_high n p m {} i {}; h i {} }

// [mem 0 n] are the indexes smaller than [len].
val mem_less : ∀n∈nat, ∀len q∈uint64, n ≡ to_nat len ⇒ mem 0u64 n q ⇒ q < len =
  fun n len q h hq {
    use to_nat_zero; use leq_refl n; mem_high n 0u64 len {} q {} }

val zero_leq64 : ∀x∈uint64, 0u64 ≤ x =
  fun x { use to_nat_zero; use leq_nat 0u64 x; use zero_leq (to_nat x); qed }

// The array has the indexes from 0 to [len + len].
val inside_two : ∀a, ∀len∈uint64, len ≤ len + len ⇒
    ∀f∈(between⟨0u64,len + len⟩ ⇒ a), ∀q∈uint64, q ≤ len + len ⇒
    inside (array_init 0u64 (len + len) f) q =
  fun len h f q hq { let m = len + len; use inside_init 0u64 m f q; use zero_leq64 q; qed }

type both_regions⟨len,l⟩ = ∃h:ι, h∈
  { sum   : to_nat (len + len) ≡ l +ₙ l
  ; low   : to_nat 0u64 +ₙ l ≤ₙ to_nat (len + len)
  ; high  : to_nat len +ₙ l ≤ₙ to_nat (len + len)
  ; s1    : simple 0u64 l
  ; s2    : simple len l
  ; apart : apart⟨0u64,l,len,l⟩ }
val two_regions : ∀len∈uint64, ∀l∈nat, l ≡ to_nat len ⇒ len ≤ len + len ⇒ both_regions⟨len,l⟩ =
  fun len l hl h {
    let m = len + len; let ll = l +ₙ l;
    use add_nat len len {}; use to_nat_zero; use leq_add_l l l; use leq_refl ll;
    use simple_all ll 0u64 m {}; use after_nat l 0u64 len {};
    use add_comm 0u64 len; use add_zero len;
    use simple_left 0u64 l l {}; use simple_right 0u64 l l {};
    let ap : apart⟨0u64,l,len,l⟩ = fun i hi { apart_add 0u64 l l {} i {} };
    { sum = {}, low = {}, high = {}, s1 = {}, s2 = {}, apart = ap } }

// The array [u] contains the elements of [t] sorted by [o].
type stable⟨i,ix,a,o,d,t,n⟩ = ∃u,
  { t    : u∈array⟨i,a⟩
  ; same : ∀k∈i, inside u k ≡ inside t k
  ; min  : array_min u ≡ array_min t
  ; list : elements ix d u 0u64 n ≡ isort o (elements ix d t 0u64 n) }

// The elements of [t], and then [d].
val pick : ∀i a, ∀ix∈indexes⟨i⟩, ∀t∈array⟨i,a⟩,
    ∀h∈(ix.leq (array_min t) (array_max t)),
    ∀n∈uint64, ∀hn∈(n ≡ ix.dist (array_min t) (array_max t)), ∀s1∈(n < n + 1u64), ∀d∈a, uint64 ⇒ a =
  fun ix t h n hn s1 d j {
    if j < n + 1u64 {
      use next_lt j n {} {}; use index_at ix t {} j {}; array_get t (ix.shift (array_min t) j)
    } else { d } }
val pick_at : ∀i a, ∀ix∈indexes⟨i⟩, ∀t∈array⟨i,a⟩,
    ∀h∈(ix.leq (array_min t) (array_max t)),
    ∀n∈uint64, ∀hn∈(n ≡ ix.dist (array_min t) (array_max t)), ∀s1∈(n < n + 1u64), ∀d∈a,
    ∀j∈uint64, j < n + 1u64 ⇒ pick ix t h n hn s1 d j ≡ at ix d t j =
  fun ix t h n hn s1 d j hj {
    use next_lt j n {} {}; use index_at ix t {} j {}; let k = ix.shift (array_min t) j; qed }

// The elements of [t], and a free place for the result.
val two_copies : ∀i a, ∀ix∈indexes⟨i⟩, ∀t∈array⟨i,a⟩,
    ∀h∈(ix.leq (array_min t) (array_max t)),
    ∀n∈uint64, ∀hn∈(n ≡ ix.dist (array_min t) (array_max t)), ∀s1∈(n < n + 1u64), ∀d∈a,
    array⟨uint64,a⟩ =
  fun ix t h n hn s1 d {
    let f = pick ix t h n hn s1 d; array_init 0u64 ((n + 1u64) + (n + 1u64)) f }
val two_copies_inside : ∀i a, ∀ix∈indexes⟨i⟩, ∀t∈array⟨i,a⟩,
    ∀h∈(ix.leq (array_min t) (array_max t)),
    ∀n∈uint64, ∀hn∈(n ≡ ix.dist (array_min t) (array_max t)), ∀s1∈(n < n + 1u64), ∀d∈a,
    ∀q∈uint64, q ≤ (n + 1u64) + (n + 1u64) ⇒ inside (two_copies ix t h n hn s1 d) q =
  fun ix t h n hn s1 d q hq {
    use zero_leq64 q; let m = (n + 1u64) + (n + 1u64);
    let f = pick ix t h n hn s1 d; use inside_init 0u64 m f q; qed }
val two_copies_cell : ∀i a, ∀ix∈indexes⟨i⟩, ∀t∈array⟨i,a⟩,
    ∀h∈(ix.leq (array_min t) (array_max t)),
    ∀n∈uint64, ∀hn∈(n ≡ ix.dist (array_min t) (array_max t)), ∀s1∈(n < n + 1u64), ∀d∈a,
    n + 1u64 ≤ (n + 1u64) + (n + 1u64) ⇒ ∀q∈uint64, q < n + 1u64 ⇒
    cell d (two_copies ix t h n hn s1 d) q ≡ at ix d t q =
  fun ix t h n hn s1 d s2 q hq {
    use zero_leq64 q; let m = (n + 1u64) + (n + 1u64);
    use lt_leq q (n + 1u64) {}; use leq_trans64 q (n + 1u64) m {} {};
    let f = pick ix t h n hn s1 d; use inside_init 0u64 m f q; use get_init 0u64 m f q;
    use pick_at ix t h n hn s1 d q {}; let b = array_init 0u64 m f; qed }

// The array with the bounds [lo] and [hi], and the elements of [c] after the index [len].
type filled⟨c,len,n⟩ = ∀q∈uint64, q ≤ n ⇒ inside c (len + q)
val take_from : ∀i a, ∀ix∈indexes⟨i⟩, ∀lo hi∈i, ∀n len∈uint64, ∀hn∈(n ≡ ix.dist lo hi),
    ∀c∈array⟨uint64,a⟩, filled⟨c,len,n⟩ ⇒ range⟨ix,i,lo,hi⟩ ⇒ a =
  fun ix lo hi n len hn c w k {
    use dist_leq ix lo hi k {} {}; let q = ix.dist lo k; use w q {}; array_get c (len + q) }

val extract : ∀i a, ∀ix∈indexes⟨i⟩, ∀lo hi∈i, ∀n len∈uint64, ∀hn∈(n ≡ ix.dist lo hi),
    ∀c∈array⟨uint64,a⟩, filled⟨c,len,n⟩ ⇒ array⟨i,a⟩ =
  fun ix lo hi n len hn c w { let g = take_from ix lo hi n len hn c w; ix.init lo hi g }

val extract_min : ∀i a, ∀ix∈indexes⟨i⟩, ∀lo hi∈i, ∀n len∈uint64, ∀hn∈(n ≡ ix.dist lo hi),
    ∀c∈array⟨uint64,a⟩, ∀w∈filled⟨c,len,n⟩, ix.leq lo hi ⇒
    array_min (extract ix lo hi n len hn c w) ≡ lo =
  fun ix lo hi n len hn c w h {
    let g = take_from ix lo hi n len hn c w; init_min ix lo hi g {} }

val extract_inside : ∀i a, ∀ix∈indexes⟨i⟩, ∀lo hi∈i, ∀n len∈uint64, ∀hn∈(n ≡ ix.dist lo hi),
    ∀c∈array⟨uint64,a⟩, ∀w∈filled⟨c,len,n⟩, ∀k∈i,
    inside (extract ix lo hi n len hn c w) k ≡ (ix.leq lo k && ix.leq k hi) =
  fun ix lo hi n len hn c w k {
    let g = take_from ix lo hi n len hn c w; ix.inside_init lo hi g k }

val shift_between : ∀i, ∀ix∈indexes⟨i⟩, ∀lo hi∈i, ix.leq lo hi ⇒ ∀j∈uint64, j ≤ ix.dist lo hi ⇒
    (ix.leq lo (ix.shift lo j) && ix.leq (ix.shift lo j) hi) =
  fun ix lo hi h j hj {
    let k = ix.shift lo j; let a = ix.code lo; let b = ix.code hi;
    use ix.order lo hi; use ix.diff lo hi {}; use ix.move lo hi j {} {}; use shift_leq a b j {} {};
    use ix.order lo k; use ix.order k hi; qed }

val extract_at : ∀i a, ∀ix∈indexes⟨i⟩, ∀lo hi∈i, ∀n len∈uint64, ∀hn∈(n ≡ ix.dist lo hi),
    ∀c∈array⟨uint64,a⟩, ∀w∈filled⟨c,len,n⟩, ix.leq lo hi ⇒ ∀d∈a, ∀q∈uint64, q ≤ n ⇒
    at ix d (extract ix lo hi n len hn c w) q ≡ cell d c (len + q) =
  fun ix lo hi n len hn c w h d q hq {
    let g = take_from ix lo hi n len hn c w; let u = ix.init lo hi g;
    use extract_min ix lo hi n len hn c w {};
    let k = ix.shift lo q; use shift_between ix lo hi {} q {}; use dist_shift ix lo hi {} q {};
    use ix.inside_init lo hi g k; use ix.get_init lo hi g k; use w q {};
    use dist_leq ix lo hi k {} {}; qed }

// The array [u] contains the elements of [t] sorted by [o].
type stable⟨i,ix,a,o,d,t,n⟩ = ∃u,
  { t    : u∈array⟨i,a⟩
  ; same : ∀k∈i, inside u k ≡ inside t k
  ; min  : array_min u ≡ array_min t
  ; list : elements ix d u 0u64 n ≡ isort o (elements ix d t 0u64 n) }
close pick two_copies extract take_from

val sort_nonempty : ∀i a, ∀ix∈indexes⟨i⟩, ∀o∈total_preorder⟨a⟩, ∀t∈array⟨i,a⟩,
    ix.leq (array_min t) (array_max t) ⇒
    ∀n∈uint64, n ≡ ix.dist (array_min t) (array_max t) ⇒ n < n + 1u64 ⇒
    n + 1u64 ≤ (n + 1u64) + (n + 1u64) ⇒ ∀d∈a, stable⟨i,ix,a,o,d,t,to_nat (n + 1u64)⟩ =
  fun ix o t h n hn s1 s2 d {
    let len = n + 1u64; let m = len + len; let l = to_nat len;
    let lo = array_min t; let hi = array_max t;
    let b = two_copies ix t h n hn s1 d;
    let inb : (∀q∈uint64, q < m ⇒ inside b q) = fun q hq {
      use lt_leq q m {}; two_copies_inside ix t h n hn s1 d q {} };
    let r = two_regions len l {} {}; use r.low; use r.high; use r.s1; use r.s2;
    let w1 = region_all b m inb l 0u64 {}; let w2 = region_all b m inb l len {};
    let s = sort_to o d b 0u64 len l len {} w1 w2 {} {} r.apart;
    let c = s.t;
    let w : filled⟨c,len,n⟩ = fun q hq {
      use s.same (len + q); use add_sub len len; use lt_leq n len {}; use leq_trans64 q n len {} {};
      use shift_leq len m q {} {}; two_copies_inside ix t h n hn s1 d (len + q) {} };
    let u = extract ix lo hi n len hn c w;
    let e1 : (∀q∈uint64, mem 0u64 l q ⇒ at ix d t q ≡ cell d b (0u64 + q)) = fun q hq {
      use mem_less l len q {} {}; use add_comm 0u64 q; use add_zero q;
      use two_copies_cell ix t h n hn s1 d {} q {}; qed };
    let e2 : (∀q∈uint64, mem 0u64 l q ⇒ at ix d u q ≡ cell d c (len + q)) = fun q hq {
      use mem_less l len q {} {}; use next_lt q n {} {};
      extract_at ix lo hi n len hn c w {} d q {} };
    use elements_slice ix d t b 0u64 0u64 l e1; use elements_slice ix d u c len 0u64 l e2;
    use add_zero 0u64; use add_zero len; use s.list;
    { t    = u
    , same = fun k { use extract_inside ix lo hi n len hn c w k; use ix.bounds t k; qed }
    , min  = extract_min ix lo hi n len hn c w {}
    , list = {} }
  }

// An array that would not fit in memory is not sorted.
val stable_sort : ∀i a, indexes⟨i⟩ ⇒ total_preorder⟨a⟩ ⇒ array⟨i,a⟩ ⇒ array⟨i,a⟩ = fun ix o t {
  let lo = array_min t; let hi = array_max t;
  if ix.leq lo hi {
    let n = ix.dist lo hi;
    if n < n + 1u64 {
      if n + 1u64 ≤ (n + 1u64) + (n + 1u64) {
        use ix.bounds t lo; use index_refl ix lo;
        (sort_nonempty ix o t {} n {} {} {} (array_get t lo)).t
      } else { t }
    } else { t }
  } else { t }
}

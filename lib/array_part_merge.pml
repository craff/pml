// Merge of two arrays in a part of another one, for all the types of indexes.
include lib.bool
include lib.order
include lib.list
include lib.list_proofs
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

// There are [n] and [m] elements, and [d] places for them.
type total⟨n:τ,m:τ,d:τ⟩ = to_nat d ≡ to_nat n +ₙ to_nat m
val total_next : ∀n m d∈uint64, ¬ n =? 0u64 ⇒ ¬ d =? 0u64 ⇒ total⟨n,m,d⟩ ⇒ total⟨n - 1u64,m,d - 1u64⟩ = fun n m d h1 h2 h {
  use dec64 n {}; use dec64 d {}; let e = to_nat (d - 1u64); let a = to_nat (n - 1u64); let b = to_nat m; let s = a +ₙ b;
  show S[e] ≡ S[s]; qed }
val total_swap : ∀n m d∈uint64, total⟨n,m,d⟩ ⇒ total⟨m,n,d⟩ = fun n m d h { use nat_add_comm (to_nat n) (to_nat m); qed }

//// Merge ///////////////////////////////////////////////////////////////////

// Is the next element the one of [s]?
val s_first : ∀i j a, ∀ix∈indexes⟨i⟩, ∀jx∈indexes⟨j⟩, total_preorder⟨a⟩ ⇒
    ∀s∈array⟨i,a⟩, ∀t∈array⟨j,a⟩, ∀n m∈uint64, ∀p∈i, ∀q∈j,
    region⟨ix,array_min s,array_max s,p,n⟩ ⇒ region⟨jx,array_min t,array_max t,q,m⟩ ⇒ bool = fun ix jx o s t n m p q h1 h2 {
  if n =? 0u64 { false } else { if m =? 0u64 { true } else {
    use region_inside ix (array_min s) (array_max s) s p n {} {};
    use region_inside jx (array_min t) (array_max t) t q m {} {};
    o.cmp (array_get s p) (array_get t q) } } }
val s_first_pos : ∀i j a, ∀ix∈indexes⟨i⟩, ∀jx∈indexes⟨j⟩, ∀o∈total_preorder⟨a⟩, ∀s∈array⟨i,a⟩, ∀t∈array⟨j,a⟩, ∀n m∈uint64, ∀p∈i, ∀q∈j,
    ∀h1∈region⟨ix,array_min s,array_max s,p,n⟩, ∀h2∈region⟨jx,array_min t,array_max t,q,m⟩, s_first ix jx o s t n m p q h1 h2 ⇒ ¬ n =? 0u64 = fun ix jx o s t n m p q h1 h2 h {
  if n =? 0u64 { ✂ } else { qed } }
val t_first_pos : ∀i j a, ∀ix∈indexes⟨i⟩, ∀jx∈indexes⟨j⟩, ∀o∈total_preorder⟨a⟩, ∀s∈array⟨i,a⟩, ∀t∈array⟨j,a⟩, ∀n m∈uint64, ∀p∈i, ∀q∈j, ∀d∈uint64,
    ∀h1∈region⟨ix,array_min s,array_max s,p,n⟩, ∀h2∈region⟨jx,array_min t,array_max t,q,m⟩, ¬ s_first ix jx o s t n m p q h1 h2 ⇒ ¬ d =? 0u64 ⇒ total⟨n,m,d⟩ ⇒ ¬ m =? 0u64 =
  fun ix jx o s t n m p q d h1 h2 h h3 h4 {
    if m =? 0u64 { if n =? 0u64 {
      use eq_equal n 0u64 {}; use eq_equal m 0u64 {}; use to_nat_zero; use dec64 d {}; let e = to_nat (d - 1u64);
      ✂ } else { ✂ } } else { qed } }

// The [n] elements of [s] from [p], and the [m] ones of [t] from [q], go to the indexes of [r] from [c].
val rec #loop merge_part : ∀i j k a, ∀ix∈indexes⟨i⟩, ∀jx∈indexes⟨j⟩, ∀kx∈indexes⟨k⟩, ∀o∈total_preorder⟨a⟩,
    ∀s∈array⟨i,a⟩, ∀t∈array⟨j,a⟩, ∀lo hi∈k, ∀r∈between_part⟨k,any,lo,hi⟩, ∀w, ∀z∈sized64⟨w⟩, ∀n m∈uint64, ∀p∈i, ∀q∈j, ∀c∈k,
    region⟨ix,array_min s,array_max s,p,n⟩ ⇒ region⟨jx,array_min t,array_max t,q,m⟩ ⇒ region⟨kx,lo,hi,c,z.int⟩ ⇒
    total⟨n,m,z.int⟩ ⇒
    between_part⟨k,any,lo,hi⟩ =
  fun ix jx kx o s t lo hi r z n m p q c h1 h2 h3 h {
    let d = z.int; let ls = array_min s; let hs = array_max s; let lt = array_min t; let ht = array_max t;
    case z {
      0u64     → r
      z + 1u64 →
        let e = d - 1u64; show z.int ≡ e; let c' = kx.shift c 1u64;
        use region_inside kx lo hi r c d {} {}; use region_rest kx lo hi c d {} {};
        if s_first ix jx o s t n m p q {} {} {
          let f = s_first_pos ix jx o s t n m p q {} {} {}; use region_inside ix ls hs s p n {} {};
          use region_rest ix ls hs p n {} {}; use total_next n m d {} {} {};
          let x = array_get s p; let r' = part_update r c x; let n' = n - 1u64; let p' = ix.shift p 1u64;
          merge_part ix jx kx o s t lo hi r' z n' m p' q c' {} {} {} {}
        } else {
          let f = t_first_pos ix jx o s t n m p q d {} {} {} {} {}; use region_inside jx lt ht t q m {} {};
          use region_rest jx lt ht q m {} {}; use total_swap n m d {}; use total_next m n d {} {} {};
          let x = array_get t q; let r' = part_update r c x; let m' = m - 1u64; let q' = jx.shift q 1u64;
          use total_swap m' n e {};
          merge_part ix jx kx o s t lo hi r' z n m' p q' c' {} {} {} {}
        } } }

//// Laws ////////////////////////////////////////////////////////////////////

// The elements before [c] do not change.
val rec merge_part_before : ∀i j k a, ∀ix∈indexes⟨i⟩, ∀jx∈indexes⟨j⟩, ∀kx∈indexes⟨k⟩, ∀o∈total_preorder⟨a⟩,
    ∀s∈array⟨i,a⟩, ∀t∈array⟨j,a⟩, ∀lo hi∈k, ∀r∈between_part⟨k,any,lo,hi⟩, ∀w, ∀z∈sized64⟨w⟩, ∀n m∈uint64, ∀p∈i, ∀q∈j, ∀c∈k,
    region⟨ix,array_min s,array_max s,p,n⟩ ⇒ region⟨jx,array_min t,array_max t,q,m⟩ ⇒ region⟨kx,lo,hi,c,z.int⟩ ⇒
    total⟨n,m,z.int⟩ ⇒
    ∀l∈k, kx.leq lo l ⇒ kx.leq l hi ⇒ ¬ kx.leq c l ⇒
    array_get (merge_part ix jx kx o s t lo hi r z n m p q c {} {} {} {}) l ≡ array_get r l =
  fun ix jx kx o s t lo hi r z n m p q c h1 h2 h3 h l h4 h5 h6 {
    let d = z.int; let ls = array_min s; let hs = array_max s; let lt = array_min t; let ht = array_max t;
    case z {
      0u64     → qed
      z + 1u64 →
        let e = d - 1u64; show z.int ≡ e; let c' = kx.shift c 1u64;
        use region_inside kx lo hi r c d {} {}; use region_rest kx lo hi c d {} {};
        if s_first ix jx o s t n m p q {} {} {
          let f = s_first_pos ix jx o s t n m p q {} {} {}; use region_inside ix ls hs s p n {} {};
          use region_rest ix ls hs p n {} {}; use total_next n m d {} {} {};
          let x = array_get s p; let r' = part_update r c x; let n' = n - 1u64; let p' = ix.shift p 1u64;
          use update_part r c x; use set_part r c x; use inside_bounds kx lo hi r l {} {};
          use get_set_other r c x l (fun g { use index_refl kx c; ✂ });
          if e =? 0u64 { case z { 0u64 → qed | _ + 1u64 → ✂ } } else {
          use index_apart kx c hi e {} {} {}; let g = index_step kx c hi {} {}; use g.below;
          if kx.leq c' l { use index_trans kx c c' l {} {}; ✂ } else {
          use merge_part_before ix jx kx o s t lo hi r' z n' m p' q c' {} {} {} {} l {} {} {}; qed } }
        } else {
          let f = t_first_pos ix jx o s t n m p q d {} {} {} {} {}; use region_inside jx lt ht t q m {} {};
          use region_rest jx lt ht q m {} {}; use total_swap n m d {}; use total_next m n d {} {} {};
          let x = array_get t q; let r' = part_update r c x; let m' = m - 1u64; let q' = jx.shift q 1u64;
          use total_swap m' n e {};
          use update_part r c x; use set_part r c x; use inside_bounds kx lo hi r l {} {};
          use get_set_other r c x l (fun g { use index_refl kx c; ✂ });
          if e =? 0u64 { case z { 0u64 → qed | _ + 1u64 → ✂ } } else {
          use index_apart kx c hi e {} {} {}; let g = index_step kx c hi {} {}; use g.below;
          if kx.leq c' l { use index_trans kx c c' l {} {}; ✂ } else {
          use merge_part_before ix jx kx o s t lo hi r' z n m' p q' c' {} {} {} {} l {} {} {}; qed } }
        } } }

val total_none : ∀n m d∈uint64, total⟨n,m,d⟩ ⇒ d ≡ 0u64 ⇒ {} | n ≡ 0u64 | m ≡ 0u64 = fun n m d h1 h2 {
  use to_nat_zero; let a = to_nat n; let b = to_nat m; show a +ₙ b ≡ 0;
  case a { S[c] → let s = c +ₙ b; show S[s] ≡ 0; ✂ | 0 → case b { S[_] → ✂ | 0 → use to_nat_inj n 0u64 {};
  use to_nat_inj m 0u64 {}; qed } } }

// The elements of the result.
val rec merge_part_taken : ∀i j k a, ∀ix∈indexes⟨i⟩, ∀jx∈indexes⟨j⟩, ∀kx∈indexes⟨k⟩, ∀o∈total_preorder⟨a⟩,
    ∀s∈array⟨i,a⟩, ∀t∈array⟨j,a⟩, ∀lo hi∈k, ∀r∈between_part⟨k,any,lo,hi⟩, ∀w, ∀z∈sized64⟨w⟩, ∀n m∈uint64, ∀p∈i, ∀q∈j, ∀c∈k,
    region⟨ix,array_min s,array_max s,p,n⟩ ⇒ region⟨jx,array_min t,array_max t,q,m⟩ ⇒ region⟨kx,lo,hi,c,z.int⟩ ⇒
    total⟨n,m,z.int⟩ ⇒
    taken kx lo hi (merge_part ix jx kx o s t lo hi r z n m p q c {} {} {} {}) c z.int {}
    ≡ merge o (taken ix (array_min s) (array_max s) s p n {}) (taken jx (array_min t) (array_max t) t q m {}) =
  fun ix jx kx o s t lo hi r z n m p q c h1 h2 h3 h {
    let d = z.int; let ls = array_min s; let hs = array_max s; let lt = array_min t; let ht = array_max t;
    let u0 = merge_part ix jx kx o s t lo hi r z n m p q c {} {} {} {};
    case z {
      0u64     → use eq_equal d 0u64 {}; use total_none n m d {} {}; use taken_none kx lo hi r c;
      use taken_none ix ls hs s p; use taken_none jx lt ht t q; qed
      z + 1u64 →
        let e = d - 1u64; show z.int ≡ e; use taken_next kx lo hi u0 c d {} {}; let c' = kx.shift c 1u64;
        use region_inside kx lo hi r c d {} {}; use region_rest kx lo hi c d {} {};
        if s_first ix jx o s t n m p q {} {} {
          let f = s_first_pos ix jx o s t n m p q {} {} {}; use region_inside ix ls hs s p n {} {};
          use region_rest ix ls hs p n {} {}; use total_next n m d {} {} {};
          let x = array_get s p; let r' = part_update r c x; let n' = n - 1u64; let p' = ix.shift p 1u64;
          use update_part r c x; use set_part r c x; use get_set_same r c x;
          let u = merge_part ix jx kx o s t lo hi r' z n' m p' q c' {} {} {} {};
          show array_get u c ≡ x using {
            if e =? 0u64 { case z { 0u64 → qed | _ + 1u64 → ✂ } } else {
              use index_apart kx c hi e {} {} {}; let g = next_apart kx c hi {} {}; use index_refl kx c;
              merge_part_before ix jx kx o s t lo hi r' z n' m p' q c' {} {} {} {} c {} {} {} } };
          use merge_part_taken ix jx kx o s t lo hi r' z n' m p' q c' {} {} {} {}; use taken_next ix ls hs s p n {} {};
          let a1 = taken ix ls hs s p' n' {}; let b = taken jx lt ht t q m {};
          if m =? 0u64 { use eq_equal m 0u64 {}; use taken_none jx lt ht t q; use merge_nil o a1; qed } else {
            use region_inside jx lt ht t q m {} {}; use taken_next jx lt ht t q m {} {}; let y = array_get t q;
            show o.cmp x y; use region_rest jx lt ht q m {} {}; qed }
        } else {
          let f = t_first_pos ix jx o s t n m p q d {} {} {} {} {}; use region_inside jx lt ht t q m {} {};
          use region_rest jx lt ht q m {} {}; use total_swap n m d {}; use total_next m n d {} {} {};
          let x = array_get t q; let r' = part_update r c x; let m' = m - 1u64; let q' = jx.shift q 1u64;
          use total_swap m' n e {};
          use update_part r c x; use set_part r c x; use get_set_same r c x;
          let u = merge_part ix jx kx o s t lo hi r' z n m' p q' c' {} {} {} {};
          show array_get u c ≡ x using {
            if e =? 0u64 { case z { 0u64 → qed | _ + 1u64 → ✂ } } else {
              use index_apart kx c hi e {} {} {}; let g = next_apart kx c hi {} {}; use index_refl kx c;
              merge_part_before ix jx kx o s t lo hi r' z n m' p q' c' {} {} {} {} c {} {} {} } };
          use merge_part_taken ix jx kx o s t lo hi r' z n m' p q' c' {} {} {} {}; use taken_next jx lt ht t q m {} {};
          let b1 = taken jx lt ht t q' m' {}; let a = taken ix ls hs s p n {};
          if n =? 0u64 { use eq_equal n 0u64 {}; use taken_none ix ls hs s p; qed } else {
            use region_inside ix ls hs s p n {} {}; use taken_next ix ls hs s p n {} {}; let y = array_get s p;
            show ¬ o.cmp y x; use region_rest ix ls hs p n {} {}; qed }
        } } }

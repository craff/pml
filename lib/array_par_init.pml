// Creation of an array with several tasks, for all the types of indexes: each of them fills its part, without any copy.
include lib.bool
include lib.nat
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.array
include lib.index
include lib.array_part
include lib.array_take
include lib.array_par_merge
include lib.array_fill

// The values are given by a function on the indexes from [lo] to [hi].
type values⟨i,a,ix:τ,lo:τ,hi:τ⟩ = range⟨ix,i,lo,hi⟩ ⇒ a
// The indexes from [l] to [h] are between [lo] and [hi].
type inner⟨ix:τ,lo:τ,hi:τ,l:τ,h:τ⟩ = (ix.leq lo l && ix.leq h hi) ≡ true
val in_range : ∀i, ∀ix∈indexes⟨i⟩, ∀lo hi l h x∈i, inner⟨ix,lo,hi,l,h⟩ ⇒ ix.leq l x ⇒ ix.leq x h ⇒
    {} | ix.leq lo x | ix.leq x hi = fun ix lo hi l h x h1 h2 h3 {
  use index_trans ix lo l x {} {}; use index_trans ix x h hi {} {}; qed }

//// One task ////////////////////////////////////////////////////////////////

// Write the values from the index [p] to the last one, [h].
val rec #loop fill_from : ∀i a, ∀ix∈indexes⟨i⟩, ∀lo hi∈i, values⟨i,a,ix,lo,hi⟩ ⇒ ∀l h∈i, inner⟨ix,lo,hi,l,h⟩ ⇒
    between_part⟨i,any,l,h⟩ ⇒ ∀o, ∀k∈sized64⟨o⟩, ∀p∈i, ix.leq l p ⇒ ix.leq p h ⇒ ix.dist p h ≡ k.int ⇒ between_part⟨i,any,l,h⟩ =
  fun ix lo hi f l h h0 r k p h1 h2 h3 {
    let d = k.int; use in_range ix lo hi l h p {} {} {}; use inside_bounds ix l h r p {} {};
    let r' = part_update r p (f p);
    case k {
      0u64     → r'
      m + 1u64 →
        use leq_refl64 d; use index_apart ix p h d {} {} {}; let s = index_step ix p h {} {}; use s.below; use s.above; use s.dist;
        let p' = ix.shift p 1u64; use index_trans ix l p p' {} {}; let e = d - 1u64; show m.int ≡ e;
        fill_from ix lo hi f l h {} r' m p' {} {} {} } }
// The value at the index [x]: the elements before [p] do not change.
val rec fill_law : ∀i a, ∀ix∈indexes⟨i⟩, ∀lo hi∈i, ∀f∈values⟨i,a,ix,lo,hi⟩, ∀l h∈i, inner⟨ix,lo,hi,l,h⟩ ⇒
    ∀r∈between_part⟨i,any,l,h⟩, ∀o, ∀k∈sized64⟨o⟩, ∀p∈i, ix.leq l p ⇒ ix.leq p h ⇒ ix.dist p h ≡ k.int ⇒
    ∀x∈i, ix.leq l x ⇒ ix.leq x h ⇒
    array_get (fill_from ix lo hi f l h {} r k p {} {} {}) x ≡ (if ix.leq p x { f x } else { array_get r x }) =
  fun ix lo hi f l h h0 r k p h1 h2 h3 x h4 h5 {
    let d = k.int; use in_range ix lo hi l h p {} {} {}; use in_range ix lo hi l h x {} {} {};
    use inside_bounds ix l h r p {} {}; use inside_bounds ix l h r x {} {};
    let y = f p; let r' = part_update r p y; use update_part r p y; use set_part r p y; use get_set_same r p y; use index_refl ix p;
    case k {
      0u64     →
        use eq_equal d 0u64 {}; use index_zero ix p h {} {};
        if ix.leq p x { use index_anti ix p x {} {}; qed } else { use get_set_other r p y x (fun e { ✂ }); qed }
      m + 1u64 →
        use leq_refl64 d; use index_apart ix p h d {} {} {}; let s = index_step ix p h {} {}; use s.below; use s.above; use s.dist;
        let p' = ix.shift p 1u64; use index_trans ix l p p' {} {}; let e = d - 1u64; show m.int ≡ e;
        use fill_law ix lo hi f l h {} r' m p' {} {} {} x {} {}; use next_apart ix p h {} {};
        if ix.leq p x {
          if ix.leq x p { use index_anti ix p x {} {}; qed } else { use index_next_leq ix p x {}; qed }
        } else {
          use get_set_other r p y x (fun e { ✂ });
          if ix.leq p' x { use index_trans ix p p' x {} {}; ✂ } else { qed } } } }
close fill_from fill_law

//// Several tasks ///////////////////////////////////////////////////////////

// What the two tasks need to know: the first one has [c] elements among [d].
type init_split⟨ix:τ,lo:τ,hi:τ,l:τ,h:τ,c:τ,d:τ,last:τ,mid:τ⟩ =
  { cuts : cuts⟨ix,l,last,mid,h⟩ ; bytes : ix.dist l mid % 8u64 =? 0u64 ; in1 : inner⟨ix,lo,hi,l,last⟩ ; in2 : inner⟨ix,lo,hi,mid,h⟩
  ; left : full⟨ix,l,last,c⟩ ; right : full⟨ix,mid,h,d - c⟩ }
val can_split : uint64 ⇒ uint64 ⇒ bool = fun c d {
  if c =? 0u64 { false } else { if c ≤ d - 1u64 { c % 8u64 =? 0u64 } else { false } } }
val split_init : ∀i, ∀ix∈indexes⟨i⟩, ∀lo hi l h∈i, inner⟨ix,lo,hi,l,h⟩ ⇒ ∀c d∈uint64, full⟨ix,l,h,d⟩ ⇒ can_split c d ⇒
    init_split⟨ix,lo,hi,l,h,c,d,ix.shift l (c - 1u64),ix.shift l c⟩ = fun ix lo hi l h h1 c d h2 h3 {
  if c =? 0u64 { ✂ } else { if c ≤ d - 1u64 {
    use full_less c d {} {}; let b = c - 1u64; let n = d - 1u64; let g = cut_at ix l h c d {} {} {} {};
    use g.cuts; use g.left; use g.right; use g.size;
    use leq_pred_self c {}; use leq_trans64 b c n {} {}; let s = index_shift ix l h b {} {}; use s.below; use s.above;
    let s' = index_shift ix l h c {} {}; use s'.below; use s'.above;
    use index_trans ix (ix.shift l b) h hi {} {}; use index_trans ix lo l (ix.shift l c) {} {};
    { cuts = {}, bytes = {}, in1 = {}, in2 = {}, left = {}, right = {} } } else { ✂ } } }
close can_split

// The part from [l] to [h] has [d] elements.
val rec init_tasks : nat ⇒ ∀i a, ∀ix∈indexes⟨i⟩, ∀lo hi∈i, values⟨i,a,ix,lo,hi⟩ ⇒ ∀l h∈i, inner⟨ix,lo,hi,l,h⟩ ⇒
    between_part⟨i,any,l,h⟩ ⇒ ∀d∈uint64, full⟨ix,l,h,d⟩ ⇒ between_part⟨i,any,l,h⟩ = fun tasks ix lo hi f l h h1 r d h2 {
  let n = d - 1u64; let k = sized n; use index_refl ix l;
  case tasks {
    0        → fill_from ix lo hi f l h {} r k l {} {} {}
    S[tasks] →
      let c = d / 16u64 * 8u64;
      if can_split c d {
        let last = ix.shift l (c - 1u64); let mid = ix.shift l c; let e = d - c;
        let g = split_init ix lo hi l h {} c d {} {}; use g.cuts; use g.bytes;
        let r1 = part_left ix l last mid h r {} Any[{}]; let r2 = part_right ix l last mid h r {} Any[{}];
        let r1 = parallel { init_tasks tasks ix lo hi f l last g.in1 r1 c g.left };
        let r2 = init_tasks tasks ix lo hi f mid h g.in2 r2 e g.right;
        let r1 = force r1;
        part_join ix l last mid h r1 r2 {}
      } else { fill_from ix lo hi f l h {} r k l {} {} {} } } }

val join_value : ∀i a, ∀ix∈indexes⟨i⟩, ∀l last mid h∈i, ∀r1∈between_part⟨i,a,l,last⟩, ∀r2∈between_part⟨i,a,mid,h⟩,
    cuts⟨ix,l,last,mid,h⟩ ⇒ ∀x∈i, ix.leq l x ⇒ ix.leq x h ⇒ ∀y:τ,
    (ix.leq x last ⇒ array_get r1 x ≡ y) ⇒ (ix.leq mid x ⇒ array_get r2 x ≡ y) ⇒
    array_get (part_join ix l last mid h r1 r2 {}) x ≡ y = fun ix l last mid h r1 r2 q x h1 h2 g1 g2 {
  use cut_meets ix l last mid h r1 r2 {}; use join_bounds l mid h r1 r2 {} {};
  if ix.leq x last { use inside_bounds ix l last r1 x {} {}; use get_join_left l mid h r1 r2 {} x; use g1 {}; qed } else {
    use index_total ix x last {}; use index_next_leq ix last x {}; use inside_bounds ix mid h r2 x {} {};
    use get_join_right l mid h r1 r2 {} x; use g2 {}; qed } }

val rec init_tasks_law : ∀tasks∈nat, ∀i a, ∀ix∈indexes⟨i⟩, ∀lo hi∈i, ∀f∈values⟨i,a,ix,lo,hi⟩, ∀l h∈i, inner⟨ix,lo,hi,l,h⟩ ⇒
    ∀r∈between_part⟨i,any,l,h⟩, ∀d∈uint64, full⟨ix,l,h,d⟩ ⇒ ∀x∈i, ix.leq l x ⇒ ix.leq x h ⇒
    array_get (init_tasks tasks ix lo hi f l h {} r d {}) x ≡ f x = fun tasks ix lo hi f l h h1 r d h2 x h3 h4 {
  let n = d - 1u64; let k = sized n; use index_refl ix l; use in_range ix lo hi l h x {} {} {};
  case tasks {
    0        → use fill_law ix lo hi f l h {} r k l {} {} {} x {} {}; qed
    S[tasks] →
      let c = d / 16u64 * 8u64;
      if can_split c d {
        let last = ix.shift l (c - 1u64); let mid = ix.shift l c; let e = d - c;
        let g = split_init ix lo hi l h {} c d {} {}; use g.cuts; use g.bytes; use g.in1; use g.in2; use g.left; use g.right;
        let r1 = part_left ix l last mid h r {} Any[{}]; let r2 = part_right ix l last mid h r {} Any[{}];
        let u1 = init_tasks tasks ix lo hi f l last {} r1 c {}; let u2 = init_tasks tasks ix lo hi f mid h {} r2 e {};
        let g1 : (ix.leq x last ⇒ array_get u1 x ≡ f x) = fun q { use init_tasks_law tasks ix lo hi f l last {} r1 c {} x {} {}; qed };
        let g2 : (ix.leq mid x ⇒ array_get u2 x ≡ f x) = fun q { use init_tasks_law tasks ix lo hi f mid h {} r2 e {} x {} {}; qed };
        use join_value ix l last mid h u1 u2 {} x {} {} g1 g2; qed
      } else { use fill_law ix lo hi f l h {} r k l {} {} {} x {} {}; qed } } }
close init_tasks init_tasks_law

// The same array as [ix.init lo hi f]: it is filled by at most 2^[tasks] tasks.
val array_par_init : nat ⇒ ∀i a, ∀ix∈indexes⟨i⟩, ∀lo hi∈i, ∀f∈values⟨i,a,ix,lo,hi⟩,
    ∃t, t∈(array⟨i,a⟩ | t ≡ ix.init lo hi f) = fun tasks ix lo hi f {
  let i such that ix : indexes⟨i⟩; let a such that f : values⟨i,a,ix,lo,hi⟩;
  let n = ix.dist lo hi; let d = n + 1u64;
  if ix.leq lo hi { if d =? 0u64 { ix.init lo hi f } else {
    use index_refl ix lo; use index_refl ix hi; use add_sub n 1u64;
    let first : (range⟨ix,i,lo,lo⟩ ⇒ a) = fun k { use index_anti ix lo k {} {}; f k }; let one = ix.init lo lo first;
    let r = ix.new one lo hi; use new_bounds ix one lo hi {};
    let t = init_tasks tasks ix lo hi f lo hi {} r d {}; let u = part_array lo hi t; use bounds_array lo hi t;
    check { ix.init lo hi f } for { u } because {
      let g : (∀k∈range⟨ix,i,lo,hi⟩, f k ≡ array_get u k) = fun k {
        use init_tasks_law tasks ix lo hi f lo hi {} r d {} k {} {}; use inside_bounds ix lo hi t k {} {};
        use inside_bounds ix lo hi u k {} {}; use get_array lo hi t k; qed };
      use eq_init ix u lo hi f {} {} g; qed }
  } } else { ix.init lo hi f } }

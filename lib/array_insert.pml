// Insertion sort of a region of an array, in place.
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

//// Insertion sort, for the small regions ///////////////////////////////////

val rec shorter : ∀p i∈uint64, ∀n∈nat, mem p (n +ₙ 1) i ⇒ mem p (S[n] +ₙ 1) i =
  fun p i n h { use add_n_succ n 1; use add_n_succ n 0; use add_n_zero n;
                use mem_left p (n +ₙ 1) 1 i {}; let k = n +ₙ 1; use add_n_succ k 0; use add_n_zero k; qed }

val within_shorter : ∀a, ∀t∈array⟨uint64,a⟩, ∀p∈uint64, ∀n∈nat, within⟨p,S[n] +ₙ 1,t⟩ ⇒
    within⟨p,n +ₙ 1,t⟩ = fun t p n w i h { use shorter p i n {}; w i {} }

// Insert [e] in the [x] elements from [p]. The place after them is free.
val rec insert_in : ∀a, ∀o∈total_preorder⟨a⟩, ∀t∈array⟨uint64,a⟩, a ⇒ ∀p∈uint64, ∀n∈nat,
    ∀x∈uint64, n ≡ to_nat x ⇒ within⟨p,n +ₙ 1,t⟩ ⇒ array⟨uint64,a⟩ =
  fun o t e p n x hn w {
    use within_after t p x n 0 {} w;
    if x =? 0u64 { array_update t (p + x) e } else {
      use dec64 x {}; let x' = x - 1u64; let l = to_nat x';
      case n {
        Zero  → ✂
        S[n'] →
          use add_n_succ n' 1; use within_after t p x' n' 1 {} w;
          let v = array_get t (p + x');
          if o.cmp v e { array_update t (p + x) e } else {
            let c = array_update t (p + x) v;
            insert_in o c e p n' x' {}
              (within_set t (p + x) v p (n' +ₙ 1) (within_shorter t p n' w))
          }
      }
    }
  }

val rec insert_inside : ∀a, ∀o∈total_preorder⟨a⟩, ∀t∈array⟨uint64,a⟩, ∀e∈a, ∀p∈uint64, ∀n∈nat,
    ∀x∈uint64, ∀hn∈(n ≡ to_nat x), ∀w∈within⟨p,n +ₙ 1,t⟩, ∀q∈uint64,
    inside (insert_in o t e p n x hn w) q ≡ inside t q =
  fun o t e p n x hn w q {
    use within_after t p x n 0 {} w;
    if x =? 0u64 { use inside_set t (p + x) e q; qed } else {
      use dec64 x {}; let x' = x - 1u64; let l = to_nat x';
      case n {
        Zero  → ✂
        S[n'] →
          use add_n_succ n' 1; use within_after t p x' n' 1 {} w;
          let v = array_get t (p + x');
          if o.cmp v e { use inside_set t (p + x) e q; qed } else {
            let c = array_update t (p + x) v;
            use inside_set t (p + x) v q;
            use insert_inside o c e p n' x' {}
              (within_set t (p + x) v p (n' +ₙ 1) (within_shorter t p n' w)) q;
            qed
          }
      }
    }
  }

// The place [p+x] is in the region.
val last_mem : ∀p x∈uint64, ∀n∈nat, n ≡ to_nat x ⇒ mem p (n +ₙ 1) (p + x) =
  fun p x n h { use after_nat n p x {}; let q = p + x; use mem_first q 0; mem_right p n 1 q {} }

val rec insert_other : ∀a, ∀o∈total_preorder⟨a⟩, ∀d∈a, ∀t∈array⟨uint64,a⟩, ∀e∈a, ∀p∈uint64,
    ∀n∈nat, ∀x∈uint64, ∀hn∈(n ≡ to_nat x), ∀w∈within⟨p,n +ₙ 1,t⟩, ∀q∈uint64,
    mem p (n +ₙ 1) q ≡ false ⇒ cell d (insert_in o t e p n x hn w) q ≡ cell d t q =
  fun o d t e p n x hn w q hq {
    use within_after t p x n 0 {} w;
    use last_mem p x n {}; let k = p + x;
    if q =? k { use eq_equal q k {}; ✂ } else {
    if x =? 0u64 { cell_other d t k e q {} } else {
      use dec64 x {}; let x' = x - 1u64; let l = to_nat x';
      case n {
        Zero  → ✂
        S[n'] →
          use add_n_succ n' 1; use within_after t p x' n' 1 {} w;
          let v = array_get t (p + x');
          if o.cmp v e { cell_other d t k e q {} } else {
            let c = array_update t (p + x) v;
            use cell_other d t k v q {};
            if mem p (n' +ₙ 1) q { use shorter p q n' {}; ✂ } else {
            use insert_other o d c e p n' x' {}
              (within_set t (p + x) v p (n' +ₙ 1) (within_shorter t p n' w)) q {};
            qed }
          }
      }
    } }
  }

val plus_one : ∀n∈nat, n +ₙ 1 ≡ S[n] = fun n { use add_n_succ n 0; use add_n_zero n; qed }

// The last element of a region.
val slice_last : ∀a, ∀d∈a, ∀t∈array⟨uint64,a⟩, ∀p x∈uint64, ∀n∈nat, n ≡ to_nat x ⇒
    slice d t p S[n] ≡ slice d t p n @ (cell d t (p + x) :: []) =
  fun d t p x n h {
    use after_nat n p x {}; use plus_one n; use slice_add d t p n 1; let k = p + x;
    let c = cell d t k; qed }
val last_not : ∀p x∈uint64, ∀n∈nat, n ≡ to_nat x ⇒ simple p S[n] ⇒ mem p n (p + x) ≡ false =
  fun p x n h s {
    use after_nat n p x {}; use plus_one n; let k = p + x; use mem_first k 0;
    apart_not p k k n 1 (apart_add p n 1 {}) {} }

val rec insert_slice : ∀a, ∀o∈total_preorder⟨a⟩, ∀d∈a, ∀t∈array⟨uint64,a⟩, ∀e∈a, ∀p∈uint64,
    ∀n∈nat, ∀x∈uint64, ∀hn∈(n ≡ to_nat x), ∀w∈within⟨p,n +ₙ 1,t⟩,
    simple p S[n] ⇒ sorted o (slice d t p n) ⇒
    slice d (insert_in o t e p n x hn w) p S[n] ≡ merge o (slice d t p n) (e::[]) =
  fun o d t e p n x hn w s so {
    use within_after t p x n 0 {} w; let k = p + x;
    use last_not p x n {} {};
    let r = insert_in o t e p n x hn w;
    use slice_last d r p x n {};
    let l = slice d t p n;
    if x =? 0u64 {
      use to_nat_zero; use eq_equal x 0u64 {}; use cell_same d t k e;
      case n { Zero → qed | S[_] → ✂ }
    } else {
      use dec64 x {}; let x' = x - 1u64; let j = to_nat x';
      case n {
        Zero  → ✂
        S[n'] →
          use add_n_succ n' 1; use within_after t p x' n' 1 {} w;
          let k' = p + x'; let v = array_get t k';
          use slice_last d t p x' n' {}; let l' = slice d t p n';
          if o.cmp v e {
            use cell_same d t k e; use slice_set d t k e p n {};
            use merge_end o l' v e {} {}; qed
          } else {
            let c = array_update t k v; let w' = within_set t k v p (n' +ₙ 1) (within_shorter t p n' w);
            use plus_one n'; use mem_add p n' 1 k;
            if mem p n' k { ✂ } else {
              use slice_set d t k v p n' {};
              use sorted_prefix o l' (v::[]) {};
              use plus_one n; use simple_left p n 1 {};
              use insert_other o d c e p n' x' {} w' k {}; use cell_same d t k v;
              use insert_slice o d c e p n' x' {} w' {} {};
              use merge_last o l' v e {}; qed
            }
          }
      }
    }
  }

// What is not in a region is not in its parts.
val not_left : ∀p q∈uint64, ∀n m k∈nat, k ≡ n +ₙ m ⇒ mem p k q ≡ false ⇒ mem p n q ≡ false =
  fun p q n m k hk h { if mem p n q { use mem_left p n m q {}; ✂ } else { qed } }

// Insert the [y] elements from [s] in the [x] ones from [p]. This makes [len] elements.
val count_next : ∀n m∈nat, ∀x y len∈uint64, n ≡ to_nat x ⇒ S[m] ≡ to_nat y ⇒
    n +ₙ S[m] ≡ to_nat len ⇒ S[n] ≡ to_nat (x + 1u64) =
  fun n m x y len h1 h2 h3 {
    let l = to_nat len; use leq_refl l; use start_lt x m len {};
    use next_index x len {}; use to_nat_next x {}; qed }
val within_begin : ∀a, ∀t∈array⟨uint64,a⟩, ∀p∈uint64, ∀n m∈nat, within⟨p,n +ₙ S[m],t⟩ ⇒
    within⟨p,n +ₙ 1,t⟩ =
  fun t p n m w i h {
    use nat_add_assoc n 1 m; use mem_left p (n +ₙ 1) m i {}; w i {} }

val within_move : ∀a, ∀t∈array⟨uint64,a⟩, ∀p∈uint64, ∀n m∈nat, within⟨p,n +ₙ S[m],t⟩ ⇒
    within⟨p,S[n] +ₙ m,t⟩ =
  fun t p n m w i h { use add_n_succ n m; let k = n +ₙ m; w i {} }
val within_insert : ∀a, ∀o∈total_preorder⟨a⟩, ∀t∈array⟨uint64,a⟩, ∀e∈a, ∀p∈uint64, ∀n∈nat,
    ∀x∈uint64, ∀hn∈(n ≡ to_nat x), ∀w∈within⟨p,n +ₙ 1,t⟩, ∀q∈uint64, ∀k∈nat,
    within⟨q,k,t⟩ ⇒ within⟨q,k,insert_in o t e p n x hn w⟩ =
  fun o t e p n x hn w q k wq i h { use insert_inside o t e p n x {} w i; wq i {} }

val rec insert_all : ∀a, ∀o∈total_preorder⟨a⟩, ∀t∈array⟨uint64,a⟩, ∀s p∈uint64, ∀n m∈nat,
    ∀x y len∈uint64, n ≡ to_nat x ⇒ m ≡ to_nat y ⇒ n +ₙ m ≡ to_nat len ⇒
    within⟨s,m,t⟩ ⇒ within⟨p,n +ₙ m,t⟩ ⇒ array⟨uint64,a⟩ =
  fun o t s p n m x y len hn hm hl w1 w2 {
    if y =? 0u64 { t } else {
      use dec64 y {}; let y' = y - 1u64; let l = to_nat y';
      case m {
        Zero  → ✂
        S[m'] →
          use within_first t s m' w1;
          let e = array_get t s;
          let w = within_begin t p n m' w2;
          let c = insert_in o t e p n x {} w;
          use count_next n m' x y len {} {} {}; use add_n_succ n m';
          insert_all o c (s + 1u64) p S[n] m' (x + 1u64) y' len {} {} {}
            (within_insert o t e p n x {} w (s + 1u64) m' (within_next t s m' w1))
            (within_insert o t e p n x {} w p (S[n] +ₙ m') (within_move t p n m' w2))
      }
    }
  }

val rec insert_all_inside : ∀a, ∀o∈total_preorder⟨a⟩, ∀t∈array⟨uint64,a⟩, ∀s p∈uint64,
    ∀n m∈nat, ∀x y len∈uint64, ∀hn∈(n ≡ to_nat x), ∀hm∈(m ≡ to_nat y),
    ∀hl∈(n +ₙ m ≡ to_nat len), ∀w1∈within⟨s,m,t⟩, ∀w2∈within⟨p,n +ₙ m,t⟩, ∀q∈uint64,
    inside (insert_all o t s p n m x y len hn hm hl w1 w2) q ≡ inside t q =
  fun o t s p n m x y len hn hm hl w1 w2 q {
    if y =? 0u64 { qed } else {
      use dec64 y {}; let y' = y - 1u64; let l = to_nat y';
      case m {
        Zero  → ✂
        S[m'] →
          use within_first t s m' w1;
          let e = array_get t s;
          let w = within_begin t p n m' w2;
          let c = insert_in o t e p n x {} w;
          use count_next n m' x y len {} {} {}; use add_n_succ n m';
          use insert_inside o t e p n x {} w q;
          use insert_all_inside o c (s + 1u64) p S[n] m' (x + 1u64) y' len {} {} {}
            (within_insert o t e p n x {} w (s + 1u64) m' (within_next t s m' w1))
            (within_insert o t e p n x {} w p (S[n] +ₙ m') (within_move t p n m' w2)) q; qed
      }
    }
  }

val rec insert_all_other : ∀a, ∀o∈total_preorder⟨a⟩, ∀d∈a, ∀t∈array⟨uint64,a⟩, ∀s p∈uint64,
    ∀n m∈nat, ∀x y len∈uint64, ∀hn∈(n ≡ to_nat x), ∀hm∈(m ≡ to_nat y),
    ∀hl∈(n +ₙ m ≡ to_nat len), ∀w1∈within⟨s,m,t⟩, ∀w2∈within⟨p,n +ₙ m,t⟩, ∀q∈uint64,
    mem p (n +ₙ m) q ≡ false ⇒
    cell d (insert_all o t s p n m x y len hn hm hl w1 w2) q ≡ cell d t q =
  fun o d t s p n m x y len hn hm hl w1 w2 q hq {
    if y =? 0u64 { qed } else {
      use dec64 y {}; let y' = y - 1u64; let l = to_nat y';
      case m {
        Zero  → ✂
        S[m'] →
          use within_first t s m' w1;
          let e = array_get t s;
          let w = within_begin t p n m' w2;
          let c = insert_in o t e p n x {} w;
          use count_next n m' x y len {} {} {}; use add_n_succ n m';
          use nat_add_assoc n 1 m'; use mem_add p (n +ₙ 1) m' q;
          use plus_one n; let k = n +ₙ m';
          if mem p (n +ₙ 1) q { use mem_left p S[n] m' q {}; ✂ } else {
          use insert_other o d t e p n x {} w q {};
          use insert_all_other o d c (s + 1u64) p S[n] m' (x + 1u64) y' len {} {} {}
            (within_insert o t e p n x {} w (s + 1u64) m' (within_next t s m' w1))
            (within_insert o t e p n x {} w p (S[n] +ₙ m') (within_move t p n m' w2)) q {}; qed }
      }
    }
  }

// [l] is a list whose sort is already there.
val rec insert_all_slice : ∀a, ∀o∈total_preorder⟨a⟩, ∀d∈a, ∀l∈list⟨a⟩, ∀t∈array⟨uint64,a⟩,
    ∀s p∈uint64, ∀n m∈nat, ∀x y len∈uint64, ∀hn∈(n ≡ to_nat x), ∀hm∈(m ≡ to_nat y),
    ∀hl∈(n +ₙ m ≡ to_nat len), ∀w1∈within⟨s,m,t⟩, ∀w2∈within⟨p,n +ₙ m,t⟩,
    simple p (n +ₙ m) ⇒ apart⟨s,m,p,n +ₙ m⟩ ⇒ slice d t p n ≡ isort o l ⇒
    slice d (insert_all o t s p n m x y len hn hm hl w1 w2) p (n +ₙ m)
      ≡ isort o (l @ slice d t s m) =
  fun o d l t s p n m x y len hn hm hl w1 w2 si ap hs {
    if y =? 0u64 {
      use to_nat_zero; use eq_equal y 0u64 {}; use add_n_zero n; use app_nil l;
      case m { Zero → qed | S[_] → ✂ }
    } else {
      use dec64 y {}; let y' = y - 1u64; let ly = to_nat y';
      case m {
        Zero  → ✂
        S[m'] →
          use within_first t s m' w1;
          let e = array_get t s;
          let w = within_begin t p n m' w2;
          let c = insert_in o t e p n x {} w;
          use count_next n m' x y len {} {} {}; use add_n_succ n m';
          use nat_add_assoc n 1 m'; use plus_one n; let es = e::[];
          use simple_left p S[n] m' {};
          use isort_sorts o l;
          use insert_slice o d t e p n x {} w {} {};
          use isort_app o l es; let l' = l @ es;
          let r = slice d t (s + 1u64) m'; use app_asso l es r;
          let g : apart⟨s + 1u64,m',p,S[n] +ₙ m'⟩ = fun i hi { use mem_next s i m' {}; ap i {} };
          let f : (∀i∈uint64, mem (s + 1u64) m' i ⇒ cell d c i ≡ cell d t i) = fun i hi {
            use mem_next s i m' {}; use ap i {}; use not_left p i S[n] m' (S[n] +ₙ m') {} {};
            insert_other o d t e p n x {} w i {} };
          use slice_equal d c t (s + 1u64) m' f;
          use insert_all_slice o d l' c (s + 1u64) p S[n] m' (x + 1u64) y' len {} {} {}
            (within_insert o t e p n x {} w (s + 1u64) m' (within_next t s m' w1))
            (within_insert o t e p n x {} w p (S[n] +ₙ m') (within_move t p n m' w2))
            {} g {}; qed
      }
    }
  }

// Merge of two regions of an array, in place.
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

//// Indexes in the regions //////////////////////////////////////////////////

val within_first : ∀a, ∀t∈array⟨uint64,a⟩, ∀p∈uint64, ∀n∈nat, within⟨p,S[n],t⟩ ⇒ inside t p =
  fun t p n w { use eq_refl64 p; w p {} }
val within_next : ∀a, ∀t∈array⟨uint64,a⟩, ∀p∈uint64, ∀n∈nat, within⟨p,S[n],t⟩ ⇒
    within⟨p + 1u64,n,t⟩ =
  fun t p n w i h { if i =? p { w i {} } else { w i {} } }
val within_set : ∀a, ∀t∈array⟨uint64,a⟩, ∀k∈index⟨uint64,t⟩, ∀x∈a, ∀p∈uint64, ∀n∈nat,
    within⟨p,n,t⟩ ⇒ within⟨p,n,array_update t k x⟩ =
  fun t k x p n w i h { use w i {}; use inside_set t k x i; qed }
// The element after [x] ones.
val within_after : ∀a, ∀t∈array⟨uint64,a⟩, ∀p x∈uint64, ∀n m∈nat, n ≡ to_nat x ⇒
    within⟨p,n +ₙ S[m],t⟩ ⇒ inside t (p + x) =
  fun t p x n m h w {
    use after_nat n p x {}; let q = p + x;
    use eq_refl64 q; use mem_right p n S[m] q {}; w q {} }

//// Merge ///////////////////////////////////////////////////////////////////

// The [x] elements from [i], and the [y] ones from [k+x], go to the region that starts at
// [k]. The unary integers [n] and [m] are equal to [x] and [y].
val rec merge_in : ∀a, ∀o∈total_preorder⟨a⟩, ∀t∈array⟨uint64,a⟩, ∀n m∈nat, ∀i k x y∈uint64,
    n ≡ to_nat x ⇒ m ≡ to_nat y ⇒ within⟨i,n,t⟩ ⇒ within⟨k,n +ₙ m,t⟩ ⇒ array⟨uint64,a⟩ =
  fun o t n m i k x y hn hm w1 w2 {
    if x =? 0u64 { t } else {
      use dec64 x {}; let x' = x - 1u64; let l = to_nat x';
      case n {
        Zero  → ✂
        S[n'] →
          use within_first t i n' w1; use within_first t k (n' +ₙ m) w2;
          let u = array_get t i;
          if y =? 0u64 {
            let c = array_update t k u;
            merge_in o c n' m (i + 1u64) (k + 1u64) x' y {} {}
              (within_set t k u (i + 1u64) n' (within_next t i n' w1))
              (within_set t k u (k + 1u64) (n' +ₙ m) (within_next t k (n' +ₙ m) w2))
          } else {
            use dec64 y {}; let y' = y - 1u64; let l = to_nat y';
            case m {
              Zero  → ✂
              S[m'] →
                use within_after t k x n m' {} w2;
                let v = array_get t (k + x);
                if o.cmp u v {
                  let c = array_update t k u;
                  merge_in o c n' m (i + 1u64) (k + 1u64) x' y {} {}
                    (within_set t k u (i + 1u64) n' (within_next t i n' w1))
                    (within_set t k u (k + 1u64) (n' +ₙ m) (within_next t k (n' +ₙ m) w2))
                } else {
                  let c = array_update t k v;
                  use add_n_succ n' m';
                  merge_in o c n m' i (k + 1u64) x y' {} {}
                    (within_set t k v i n w1)
                    (within_set t k v (k + 1u64) (n' +ₙ m) (within_next t k (n' +ₙ m) w2))
                }
            }
          }
      }
    }
  }

//// Specification of the merge //////////////////////////////////////////////

val rec merge_inside : ∀a, ∀o∈total_preorder⟨a⟩, ∀t∈array⟨uint64,a⟩, ∀n m∈nat, ∀i k x y∈uint64,
    ∀hn∈(n ≡ to_nat x), ∀hm∈(m ≡ to_nat y), ∀w1∈within⟨i,n,t⟩, ∀w2∈within⟨k,n +ₙ m,t⟩,
    ∀q∈uint64, inside (merge_in o t n m i k x y hn hm w1 w2) q ≡ inside t q =
  fun o t n m i k x y hn hm w1 w2 q {
    if x =? 0u64 { qed } else {
      use dec64 x {}; let x' = x - 1u64; let l = to_nat x';
      case n {
        Zero  → ✂
        S[n'] →
          use within_first t i n' w1; use within_first t k (n' +ₙ m) w2;
          let u = array_get t i;
          if y =? 0u64 {
            let c = array_update t k u;
            let r = merge_in o c n' m (i + 1u64) (k + 1u64) x' y {} {}
              (within_set t k u (i + 1u64) n' (within_next t i n' w1))
              (within_set t k u (k + 1u64) (n' +ₙ m) (within_next t k (n' +ₙ m) w2));
            use merge_inside o c n' m (i + 1u64) (k + 1u64) x' y {} {}
              (within_set t k u (i + 1u64) n' (within_next t i n' w1))
              (within_set t k u (k + 1u64) (n' +ₙ m) (within_next t k (n' +ₙ m) w2)) q; use inside_set t k u q; qed
          } else {
            use dec64 y {}; let y' = y - 1u64; let l = to_nat y';
            case m {
              Zero  → ✂
              S[m'] →
                use within_after t k x n m' {} w2;
                let v = array_get t (k + x);
                if o.cmp u v {
                  let c = array_update t k u;
                  let r = merge_in o c n' m (i + 1u64) (k + 1u64) x' y {} {}
              (within_set t k u (i + 1u64) n' (within_next t i n' w1))
              (within_set t k u (k + 1u64) (n' +ₙ m) (within_next t k (n' +ₙ m) w2));
                  use merge_inside o c n' m (i + 1u64) (k + 1u64) x' y {} {}
              (within_set t k u (i + 1u64) n' (within_next t i n' w1))
              (within_set t k u (k + 1u64) (n' +ₙ m) (within_next t k (n' +ₙ m) w2)) q; use inside_set t k u q; qed
                } else {
                  let c = array_update t k v;
                  use add_n_succ n' m';
                  let r = merge_in o c n m' i (k + 1u64) x y' {} {}
              (within_set t k v i n w1)
              (within_set t k v (k + 1u64) (n' +ₙ m) (within_next t k (n' +ₙ m) w2));
                  use merge_inside o c n m' i (k + 1u64) x y' {} {}
              (within_set t k v i n w1)
              (within_set t k v (k + 1u64) (n' +ₙ m) (within_next t k (n' +ₙ m) w2)) q; use inside_set t k v q; qed
                }
            }
          }
      }
    }
  }

val mem_not_first : ∀k q∈uint64, ∀n∈nat, mem k S[n] q ≡ false ⇒ (q =? k) ≡ false =
  fun k q n h { if q =? k { ✂ } else { qed } }
val mem_not_next : ∀k q∈uint64, ∀n∈nat, mem k S[n] q ≡ false ⇒ mem (k + 1u64) n q ≡ false =
  fun k q n h { if q =? k { ✂ } else { qed } }

// The other elements do not change.
val rec merge_other : ∀a, ∀o∈total_preorder⟨a⟩, ∀d∈a, ∀t∈array⟨uint64,a⟩, ∀n m∈nat, ∀i k x y∈uint64,
    ∀hn∈(n ≡ to_nat x), ∀hm∈(m ≡ to_nat y), ∀w1∈within⟨i,n,t⟩, ∀w2∈within⟨k,n +ₙ m,t⟩,
    ∀q∈uint64, mem k (n +ₙ m) q ≡ false ⇒ cell d (merge_in o t n m i k x y hn hm w1 w2) q ≡ cell d t q =
  fun o d t n m i k x y hn hm w1 w2 q hq {
    if x =? 0u64 { qed } else {
      use dec64 x {}; let x' = x - 1u64; let l = to_nat x';
      case n {
        Zero  → ✂
        S[n'] →
          use within_first t i n' w1; use within_first t k (n' +ₙ m) w2;
          let u = array_get t i;
          if y =? 0u64 {
            let c = array_update t k u;
            let r = merge_in o c n' m (i + 1u64) (k + 1u64) x' y {} {}
              (within_set t k u (i + 1u64) n' (within_next t i n' w1))
              (within_set t k u (k + 1u64) (n' +ₙ m) (within_next t k (n' +ₙ m) w2));
            use mem_not_first k q (n' +ₙ m) {}; use mem_not_next k q (n' +ₙ m) {};
                  use merge_other o d c n' m (i + 1u64) (k + 1u64) x' y {} {}
              (within_set t k u (i + 1u64) n' (within_next t i n' w1))
              (within_set t k u (k + 1u64) (n' +ₙ m) (within_next t k (n' +ₙ m) w2)) q {}; use cell_other d t k u q {}; qed
          } else {
            use dec64 y {}; let y' = y - 1u64; let l = to_nat y';
            case m {
              Zero  → ✂
              S[m'] →
                use within_after t k x n m' {} w2;
                let v = array_get t (k + x);
                if o.cmp u v {
                  let c = array_update t k u;
                  let r = merge_in o c n' m (i + 1u64) (k + 1u64) x' y {} {}
              (within_set t k u (i + 1u64) n' (within_next t i n' w1))
              (within_set t k u (k + 1u64) (n' +ₙ m) (within_next t k (n' +ₙ m) w2));
                  use mem_not_first k q (n' +ₙ m) {}; use mem_not_next k q (n' +ₙ m) {};
                  use merge_other o d c n' m (i + 1u64) (k + 1u64) x' y {} {}
              (within_set t k u (i + 1u64) n' (within_next t i n' w1))
              (within_set t k u (k + 1u64) (n' +ₙ m) (within_next t k (n' +ₙ m) w2)) q {}; use cell_other d t k u q {}; qed
                } else {
                  let c = array_update t k v;
                  use add_n_succ n' m';
                  let r = merge_in o c n m' i (k + 1u64) x y' {} {}
              (within_set t k v i n w1)
              (within_set t k v (k + 1u64) (n' +ₙ m) (within_next t k (n' +ₙ m) w2));
                  use mem_not_first k q (n' +ₙ m) {}; use mem_not_next k q (n' +ₙ m) {};
                  use merge_other o d c n m' i (k + 1u64) x y' {} {}
              (within_set t k v i n w1)
              (within_set t k v (k + 1u64) (n' +ₙ m) (within_next t k (n' +ₙ m) w2)) q {}; use cell_other d t k v q {}; qed
                }
            }
          }
      }
    }
  }

//// The result of the merge /////////////////////////////////////////////////

val slice_set : ∀a, ∀d∈a, ∀t∈array⟨uint64,a⟩, ∀k∈index⟨uint64,t⟩, ∀x∈a, ∀p∈uint64, ∀n∈nat,
    mem p n k ≡ false ⇒ slice d (array_update t k x) p n ≡ slice d t p n =
  fun d t k x p n h {
    slice_equal d (array_update t k x) t p n (fun i hi {
      if i =? k { use eq_equal i k {}; ✂ } else { cell_other d t k x i {} } }) }

val mem_first : ∀k∈uint64, ∀n∈nat, mem k S[n] k = fun k n { use eq_refl64 k; qed }
val mem_next : ∀k q∈uint64, ∀n∈nat, mem (k + 1u64) n q ⇒ mem k S[n] q =
  fun k q n h { if q =? k { qed } else { qed } }

// If [k] is in the second region, it is not in the first one.
val apart_not : ∀p q k∈uint64, ∀n m∈nat, apart⟨p,n,q,m⟩ ⇒ mem q m k ⇒ mem p n k ≡ false =
  fun p q k n m h hk { if mem p n k { use h k {}; ✂ } else { qed } }
val apart_next : ∀p q∈uint64, ∀n m∈nat, apart⟨p,S[n],q,S[m]⟩ ⇒ apart⟨p + 1u64,n,q + 1u64,m⟩ =
  fun p q n m h j hj { use mem_next p j n {}; use h j {}; mem_not_next q j m {} }
val apart_next_right : ∀p q∈uint64, ∀n m∈nat, apart⟨p,n,q,S[m]⟩ ⇒ apart⟨p,n,q + 1u64,m⟩ =
  fun p q n m h j hj { use h j {}; mem_not_next q j m {} }

val simple_first : ∀k∈uint64, ∀n∈nat, simple k S[n] ⇒ mem (k + 1u64) n k ≡ false =
  fun k n h { if mem (k + 1u64) n k { ✂ } else { qed } }
val simple_next : ∀k∈uint64, ∀n∈nat, simple k S[n] ⇒ simple (k + 1u64) n =
  fun k n h { if mem (k + 1u64) n k { ✂ } else { qed } }

// The first element of the region is not in what remains of the second part.
val not_second : ∀k x∈uint64, ∀n m∈nat, S[n] ≡ to_nat x ⇒ simple k (S[n] +ₙ m) ⇒
    mem (k + x) m k ≡ false =
  fun k x n m hn s {
    use after_nat S[n] k x {}; use mem_first k n; apart_add k S[n] m {} k {} }

val rec merge_slice : ∀a, ∀o∈total_preorder⟨a⟩, ∀d∈a, ∀t∈array⟨uint64,a⟩, ∀n m∈nat, ∀i k x y∈uint64,
    ∀hn∈(n ≡ to_nat x), ∀hm∈(m ≡ to_nat y), ∀w1∈within⟨i,n,t⟩, ∀w2∈within⟨k,n +ₙ m,t⟩,
    simple k (n +ₙ m) ⇒ apart⟨i,n,k,n +ₙ m⟩ ⇒
    slice d (merge_in o t n m i k x y hn hm w1 w2) k (n +ₙ m) ≡ merge o (slice d t i n) (slice d t (k + x) m) =
  fun o d t n m i k x y hn hm w1 w2 s ap {
    if x =? 0u64 { use to_nat_zero; use eq_equal x 0u64 {}; use add_zero k; case n { Zero → qed | S[_] → ✂ } } else {
      use dec64 x {}; let x' = x - 1u64; let l = to_nat x';
      case n {
        Zero  → ✂
        S[n'] →
          use within_first t i n' w1; use within_first t k (n' +ₙ m) w2;
          let u = array_get t i;
          if y =? 0u64 {
            let c = array_update t k u;
            let r = merge_in o c n' m (i + 1u64) (k + 1u64) x' y {} {}
              (within_set t k u (i + 1u64) n' (within_next t i n' w1))
              (within_set t k u (k + 1u64) (n' +ₙ m) (within_next t k (n' +ₙ m) w2));
            use to_nat_zero; use eq_equal y 0u64 {};
            case m { S[_] → ✂ | Zero →
                  let nm = n' +ₙ m;
                  use simple_first k nm {}; use simple_next k nm {}; use mem_first k nm;
                  use apart_not i k k n S[nm] ap {}; use mem_not_next i k n' {};
                  use not_second k x n' m {} {};
                  use slice_set d t k u (i + 1u64) n' {}; use slice_set d t k u (k + x) m {};
                  use add_sub_assoc k 1u64 x; use cell_same d t k u;
                  use merge_other o d c n' m (i + 1u64) (k + 1u64) x' y {} {}
              (within_set t k u (i + 1u64) n' (within_next t i n' w1))
              (within_set t k u (k + 1u64) (n' +ₙ m) (within_next t k (n' +ₙ m) w2)) k {};
                  use merge_slice o d c n' m (i + 1u64) (k + 1u64) x' y {} {}
              (within_set t k u (i + 1u64) n' (within_next t i n' w1))
              (within_set t k u (k + 1u64) (n' +ₙ m) (within_next t k (n' +ₙ m) w2)) {} (apart_next i k n' nm ap);
                  let l1 = slice d t (i + 1u64) n'; use merge_nil o l1; qed }
          } else {
            use dec64 y {}; let y' = y - 1u64; let l = to_nat y';
            case m {
              Zero  → ✂
              S[m'] →
                use within_after t k x n m' {} w2;
                let v = array_get t (k + x);
                if o.cmp u v {
                  let c = array_update t k u;
                  let r = merge_in o c n' m (i + 1u64) (k + 1u64) x' y {} {}
              (within_set t k u (i + 1u64) n' (within_next t i n' w1))
              (within_set t k u (k + 1u64) (n' +ₙ m) (within_next t k (n' +ₙ m) w2));
                  let nm = n' +ₙ m;
                  use simple_first k nm {}; use simple_next k nm {}; use mem_first k nm;
                  use apart_not i k k n S[nm] ap {}; use mem_not_next i k n' {};
                  use not_second k x n' m {} {};
                  use slice_set d t k u (i + 1u64) n' {}; use slice_set d t k u (k + x) m {};
                  use add_sub_assoc k 1u64 x; use cell_same d t k u;
                  use merge_other o d c n' m (i + 1u64) (k + 1u64) x' y {} {}
              (within_set t k u (i + 1u64) n' (within_next t i n' w1))
              (within_set t k u (k + 1u64) (n' +ₙ m) (within_next t k (n' +ₙ m) w2)) k {};
                  use merge_slice o d c n' m (i + 1u64) (k + 1u64) x' y {} {}
              (within_set t k u (i + 1u64) n' (within_next t i n' w1))
              (within_set t k u (k + 1u64) (n' +ₙ m) (within_next t k (n' +ₙ m) w2)) {} (apart_next i k n' nm ap);
                  let l1 = slice d t (i + 1u64) n'; let l2 = slice d t ((k + x) + 1u64) m'; qed
                } else {
                  let c = array_update t k v;
                  use add_n_succ n' m';
                  let r = merge_in o c n m' i (k + 1u64) x y' {} {}
              (within_set t k v i n w1)
              (within_set t k v (k + 1u64) (n' +ₙ m) (within_next t k (n' +ₙ m) w2));
                  let nm = n' +ₙ m;
                  use simple_first k nm {}; use simple_next k nm {}; use mem_first k nm;
                  use apart_not i k k n S[nm] ap {};
                  use not_second k x n' m {} {}; use mem_not_next (k + x) k m' {};
                  use slice_set d t k v i n {}; use slice_set d t k v ((k + x) + 1u64) m' {};
                  use add_assoc k 1u64 x; use add_comm 1u64 x; use add_assoc k x 1u64;
                  use cell_same d t k v;
                  use merge_other o d c n m' i (k + 1u64) x y' {} {}
              (within_set t k v i n w1)
              (within_set t k v (k + 1u64) (n' +ₙ m) (within_next t k (n' +ₙ m) w2)) k {};
                  use merge_slice o d c n m' i (k + 1u64) x y' {} {}
              (within_set t k v i n w1)
              (within_set t k v (k + 1u64) (n' +ₙ m) (within_next t k (n' +ₙ m) w2)) {} (apart_next_right i k n nm ap);
                  let l1 = slice d t (i + 1u64) n'; let l2 = slice d t ((k + x) + 1u64) m'; qed
                }
            }
          }
      }
    }
  }

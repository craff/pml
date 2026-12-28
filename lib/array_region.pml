// Regions of an array: [n] indexes from [p]. The indexes are computed modulo 2^64, so there
// is nothing to prove about overflows, except that the indexes of a region are different.
include lib.bool
include lib.list
include lib.nat
include lib.nat_proofs
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.array

val rec mem : uint64 ⇒ nat ⇒ uint64 ⇒ bool = fun p n q {
  case n { Zero → false | S[n] → if q =? p { true } else { mem (p + 1u64) n q } }
}
// All the indexes are different.
val rec simple : uint64 ⇒ nat ⇒ bool = fun p n {
  case n { Zero → true | S[n] → if mem (p + 1u64) n p { false } else { simple (p + 1u64) n } }
}
type apart⟨p,n,q,m⟩ = ∀i∈uint64, mem p n i ⇒ mem q m i ≡ false
type within⟨p,n,t⟩ = ∀i∈uint64, mem p n i ⇒ inside t i

// The contents of a region. The value [d] is for the indexes which are not in the array.
val cell : ∀a, a ⇒ array⟨uint64,a⟩ ⇒ uint64 ⇒ a = fun d t i {
  if inside t i { array_get t i } else { d } }
val rec slice : ∀a, a ⇒ array⟨uint64,a⟩ ⇒ uint64 ⇒ nat ⇒ list⟨a⟩ = fun d t p n {
  case n { Zero → [] | S[n] → cell d t p :: slice d t (p + 1u64) n }
}

val eq_refl64 : ∀x∈uint64, x =? x = fun x {
  use eq_nat x x; use compare_refl (to_nat x); qed }
val nat_eq_compare : ∀m n∈nat, nat_eq m n ⇒ compare m n ≡ Eq =
  fun m n h { case compare m n { Ls → ✂ | Eq → qed | Gr → ✂ } }
val eq_equal : ∀x y∈uint64, x =? y ⇒ x ≡ y = fun x y h {
  use eq_nat x y; use nat_eq_compare (to_nat x) (to_nat y) {};
  use compare_eq (to_nat x) (to_nat y) {}; use to_nat_inj x y {}; qed }
val eq_sym64 : ∀x y∈uint64, (x =? y) ≡ (y =? x) = fun x y {
  use eq_refl64 x; use eq_refl64 y;
  if x =? y { use eq_equal x y {}; qed } else {
    if y =? x { use eq_equal y x {}; ✂ } else { qed } } }

//// Change of one element ///////////////////////////////////////////////////

val cell_same : ∀a, ∀d∈a, ∀t∈array⟨uint64,a⟩, ∀k∈index⟨uint64,t⟩, ∀x∈a,
    cell d (array_update t k x) k ≡ x =
  fun d t k x { use inside_set t k x k; use get_set_same t k x; qed }
val cell_other : ∀a, ∀d∈a, ∀t∈array⟨uint64,a⟩, ∀k∈index⟨uint64,t⟩, ∀x∈a, ∀i∈uint64,
    (i =? k) ≡ false ⇒ cell d (array_update t k x) i ≡ cell d t i =
  fun d t k x i h {
    use inside_set t k x i;
    if inside t i {
      use get_set_other t k x i (fun e { use eq_refl64 i; ✂ }); qed } else { qed }
  }

// The contents only depend on the elements of the region.
val rec slice_equal : ∀a, ∀d∈a, ∀t u∈array⟨uint64,a⟩, ∀p∈uint64, ∀n∈nat,
    (∀i∈uint64, mem p n i ⇒ cell d t i ≡ cell d u i) ⇒ slice d t p n ≡ slice d u p n =
  fun d t u p n h {
    case n {
      Zero → qed
      S[n] → use eq_refl64 p; use h p {};
             use slice_equal d t u (p + 1u64) n (fun i hi {
               if i =? p { h i {} } else { h i {} } }); qed
    }
  }

//// Division of a region ////////////////////////////////////////////////////

// The position after [n] indexes.
val rec after : uint64 ⇒ nat ⇒ uint64 =
  fun p n { case n { Zero → p | S[n] → after (p + 1u64) n } }

val rec mem_add : ∀p∈uint64, ∀m n∈nat, ∀i∈uint64,
    mem p (m +ₙ n) i ≡ (mem p m i || mem (after p m) n i) =
  fun p m n i {
    case m { Zero → qed
           | S[m] → if i =? p { qed } else { use mem_add (p + 1u64) m n i; qed } }
  }
val mem_left : ∀p∈uint64, ∀m n∈nat, ∀i∈uint64, mem p m i ⇒ mem p (m +ₙ n) i =
  fun p m n i h { use mem_add p m n i; qed }
val mem_right : ∀p∈uint64, ∀m n∈nat, ∀i∈uint64, mem (after p m) n i ⇒ mem p (m +ₙ n) i =
  fun p m n i h { use mem_add p m n i; if mem p m i { qed } else { qed } }
val rec slice_add : ∀a, ∀d∈a, ∀t∈array⟨uint64,a⟩, ∀p∈uint64, ∀m n∈nat,
    slice d t p (m +ₙ n) ≡ slice d t p m @ slice d t (after p m) n =
  fun d t p m n {
    case m {
      Zero → qed
      S[m] → use slice_add d t (p + 1u64) m n;
             let c = cell d t p; let k = m +ₙ n;
             let l1 = slice d t (p + 1u64) m; let l2 = slice d t (after (p + 1u64) m) n;
             let l = slice d t (p + 1u64) k; qed }
  }
val rec simple_left : ∀p∈uint64, ∀m n∈nat, simple p (m +ₙ n) ⇒ simple p m =
  fun p m n h {
    case m { Zero → qed
           | S[m] → let k = m +ₙ n;
                    if mem (p + 1u64) k p { ✂ } else {
                      use simple_left (p + 1u64) m n {};
                      if mem (p + 1u64) m p { use mem_left (p + 1u64) m n p {} }
                      else { qed } } }
  }
val rec simple_right : ∀p∈uint64, ∀m n∈nat, simple p (m +ₙ n) ⇒ simple (after p m) n =
  fun p m n h {
    case m { Zero → qed
           | S[m] → let k = m +ₙ n;
                    if mem (p + 1u64) k p { ✂ } else { simple_right (p + 1u64) m n {} } }
  }
val rec apart_add : ∀p∈uint64, ∀m n∈nat, simple p (m +ₙ n) ⇒ apart⟨p,m,after p m,n⟩ =
  fun p m n h i hi {
    case m { Zero → ✂
           | S[m] → let k = m +ₙ n;
                    if mem (p + 1u64) k p { ✂ } else {
                      if i =? p {
                        use eq_equal i p {};
                        if mem (after (p + 1u64) m) n p {
                          use mem_right (p + 1u64) m n p {}
                        } else { qed }
                      } else { apart_add (p + 1u64) m n {} i {} } } }
  }

//// Regions and machine integers ////////////////////////////////////////////

val dec64 : ∀n∈uint64, (n =? 0u64) ≡ false ⇒ to_nat n ≡ S[to_nat (n - 1u64)] =
  fun n h {
    use to_nat_zero; use lt_nat 0u64 n;
    use eq_nat n 0u64;
    case to_nat n { Zero → ✂ | S[_] → use to_nat_succ n {}; qed }
  }
val zero64 : ∀n∈uint64, to_nat n ≡ 0 ⇒ n ≡ 0u64 =
  fun n h { use to_nat_zero; use to_nat_inj n 0u64 {}; qed }

val rec after_nat : ∀k∈nat, ∀p n∈uint64, k ≡ to_nat n ⇒ after p k ≡ p + n =
  fun k p n h {
    if n =? 0u64 {
      use eq_equal n 0u64 {}; use to_nat_zero; use add_zero p;
      case k { Zero → qed | S[_] → ✂ }
    } else {
      use dec64 n {}; let l = to_nat (n - 1u64);
      case k { Zero → ✂
             | S[k] → use after_nat k (p + 1u64) (n - 1u64) {};
                      use add_sub_assoc p 1u64 n; qed }
    }
  }

val nat_lt_succ : ∀m n k∈nat, m +ₙ S[n] ≤ₙ k ⇒ m <ₙ k =
  fun m n k h {
    use add_n_succ m n; let s = m +ₙ n;
    use nat_add_comm m n; use leq_add_l n m; use leq_lt_succ m s {};
    use nat_lt_leq_trans m S[s] k {} {}; qed }
val start_lt : ∀p∈uint64, ∀n∈nat, ∀m∈uint64, to_nat p +ₙ S[n] ≤ₙ to_nat m ⇒ p < m =
  fun p n m h { use nat_lt_succ (to_nat p) n (to_nat m) {}; use lt_nat p m; qed }
val to_nat_next : ∀p∈uint64, p < p + 1u64 ⇒ to_nat (p + 1u64) ≡ S[to_nat p] =
  fun p h { use lt_pos p (p + 1u64) {}; use to_nat_succ (p + 1u64) {}; use add_sub p 1u64; qed }
val nat_lt_neq : ∀m n∈nat, m <ₙ n ⇒ nat_eq m n ≡ false =
  fun m n h { case compare m n { Ls → qed | Eq → ✂ | Gr → ✂ } }
val lt_neq64 : ∀x y∈uint64, x < y ⇒ (x =? y) ≡ false =
  fun x y h { use lt_nat x y; use eq_nat x y; use nat_lt_neq (to_nat x) (to_nat y) {}; qed }

// The region from 0 to [m].
val rec mem_low : ∀n∈nat, ∀p i∈uint64, i < p ⇒ ∀m∈uint64, to_nat p +ₙ n ≤ₙ to_nat m ⇒
    mem p n i ≡ false =
  fun n p i h m hm {
    case n {
      Zero → qed
      S[n] →
        use start_lt p n m {}; use next_index p m {};
        use lt_leq i p {}; use leq_lt_trans64 i p (p + 1u64) {} {};
        use lt_neq64 i p {};
        use to_nat_next p {};
        use add_n_succ (to_nat p) n;
        use mem_low n (p + 1u64) i {} m {}; qed
    }
  }
val rec simple_all : ∀n∈nat, ∀p m∈uint64, to_nat p +ₙ n ≤ₙ to_nat m ⇒ simple p n =
  fun n p m hm {
    case n {
      Zero → qed
      S[n] →
        use start_lt p n m {}; use next_index p m {}; use to_nat_next p {};
        use add_n_succ (to_nat p) n;
        use mem_low n (p + 1u64) p {} m {};
        use simple_all n (p + 1u64) m {}; qed
    }
  }
val rec mem_high : ∀n∈nat, ∀p m∈uint64, to_nat p +ₙ n ≤ₙ to_nat m ⇒ ∀i∈uint64,
    mem p n i ⇒ i < m =
  fun n p m hm i h {
    case n {
      Zero → ✂
      S[n] →
        use start_lt p n m {}; use next_index p m {}; use to_nat_next p {};
        use add_n_succ (to_nat p) n;
        if i =? p { use eq_equal i p {}; qed } else { mem_high n (p + 1u64) m {} i {} }
    }
  }

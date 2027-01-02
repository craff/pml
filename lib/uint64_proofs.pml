// Consequences of the laws of machine integers, to prove termination.
include lib.bool
include lib.nat
include lib.nat_proofs
include lib.uint64

val to_nat_one : to_nat 1u64 ≡ S[Zero] =
  use to_nat_succ 1u64 {}; use to_nat_zero; qed

val to_nat_two : to_nat 2u64 ≡ S[S[Zero]] =
  use to_nat_succ 2u64 {}; use to_nat_one; qed

// Integers smaller than [n], with their size: this justifies recursive calls.
val rec lt_size : ∀o, ∀n∈nat^(o+ₒ1), ∀m∈nat, m <ₙ n ⇒ m∈nat^o =
  fun n m h {
    case n {
      Zero → case m { Zero → ✂ | S[_] → ✂ }
      S[n] →
        case m {
          Zero → case n { Zero → Zero | S[_] → Zero }
          S[m] →
            case n {
              Zero  → case m { Zero → ✂ | S[_] → ✂ }
              S[n'] → S[lt_size S[n'] m {}]
            }
        }
    }
  }

type size64⟨o,x⟩ = ∃k, k∈(nat^o | k ≡ to_nat x)

val size : ∀o, ∀n∈nat^(o+ₒ1), ∀x∈uint64, to_nat x <ₙ n ⇒ size64⟨o,x⟩ =
  fun n x h { let m = to_nat x; let k = lt_size n m {}; k }

// These lemmas are about the unary integers.
val rec leq_lt_succ : ∀m n∈nat, m ≤ₙ n ⇒ m <ₙ S[n] =
  fun m n h {
    case m {
      Zero → qed
      S[m] → case n {
        Zero → ✂
        S[n] → use leq_lt_succ m n {}; qed
      }
    }
  }

val rec minus_leq : ∀m n∈nat, m -ₙ n ≤ₙ m =
  fun m n {
    case m {
      Zero → case n { Zero → qed | S[_] → qed }
      S[m] → case n {
        Zero → use leq_refl m; qed
        S[n] → use minus_leq m n; use succ_leq (m -ₙ n) m {}; qed
      }
    }
  }

val minus_lt : ∀m n∈nat, Zero <ₙ n ⇒ n ≤ₙ m ⇒ m -ₙ n <ₙ m =
  fun m n h1 h2 {
    case n {
      Zero → ✂
      S[n] → case m {
        Zero → ✂
        S[m] → use minus_leq m n; use leq_lt_succ (m -ₙ n) m {}; qed
      }
    }
  }

val rec minus_pos : ∀m n∈nat, n <ₙ m ⇒ Zero <ₙ m -ₙ n =
  fun m n h {
    case m {
      Zero → case n { Zero → ✂ | S[_] → ✂ }
      S[m] → case n {
        Zero → qed
        S[n] → use minus_pos m n {}; qed
      }
    }
  }

val rec leq_double : ∀q r∈nat, q ≤ₙ q *ₙ 2 +ₙ r =
  fun q r {
    case q {
      Zero → use zero_leq r; qed
      S[k] → use leq_double k r; use succ_leq k (k *ₙ 2 +ₙ r) {}; qed
    }
  }

val half_pos : ∀q r∈nat, r <ₙ 2 ⇒ 1 <ₙ q *ₙ 2 +ₙ r ⇒ Zero <ₙ q =
  fun q r h1 h2 {
    case q {
      Zero → case r {
        Zero → ✂
        S[r] → case r { Zero → ✂ | S[r] → case r { Zero → ✂ | S[_] → ✂ } }
      }
      S[_] → qed
    }
  }

val half_lt : ∀q r∈nat, Zero <ₙ q ⇒ q <ₙ q *ₙ 2 +ₙ r =
  fun q r h {
    case q {
      Zero → ✂
      S[k] → use leq_double k r; use leq_lt_succ k (k *ₙ 2 +ₙ r) {}; qed
    }
  }

val nat_lt_leq : ∀m n∈nat, m <ₙ n ⇒ m ≤ₙ n =
  fun m n h { case compare m n { Ls → qed | Eq → ✂ | Gr → ✂ } }

// The same results for machine integers.
val sub_lt : ∀x y∈uint64, 0u64 < y ⇒ y ≤ x ⇒ x - y < x =
  fun x y h1 h2 {
    use to_nat_zero;
    use lt_nat 0u64 y; use leq_nat y x; use lt_nat (x - y) x;
    use sub_nat x y {};
    use minus_lt (to_nat x) (to_nat y) {} {};
    qed
  }

val lt_leq : ∀x y∈uint64, x < y ⇒ x ≤ y =
  fun x y h {
    use lt_nat x y; use leq_nat x y;
    use nat_lt_leq (to_nat x) (to_nat y) {};
    qed
  }

val sub_pos : ∀x y∈uint64, y < x ⇒ 0u64 < x - y =
  fun x y h {
    use lt_leq y x {};
    use to_nat_zero;
    use lt_nat y x; use lt_nat 0u64 (x - y);
    use sub_nat x y {};
    use minus_pos (to_nat x) (to_nat y) {};
    qed
  }

val add_sub_assoc : ∀x y z∈uint64, (x + y) + (z - y) ≡ x + z =
  fun x y z {
    use add_assoc x y (z - y); use add_comm y (z - y); use sub_add z y;
    qed
  }

val half : ∀x∈uint64, 1u64 < x ⇒ (0u64 < x / 2u64 && x / 2u64 < x) =
  fun x h {
    let q = x / 2u64;
    let r = x % 2u64;
    use to_nat_zero; use to_nat_one; use to_nat_two;
    use div_mod_nat x 2u64; use mod_lt x 2u64;
    use lt_nat r 2u64; use lt_nat 1u64 x; use lt_nat 0u64 q; use lt_nat q x;
    use half_pos (to_nat q) (to_nat r) {} {};
    use half_lt (to_nat q) (to_nat r) {};
    qed
  }

val is_one : ∀x∈uint64, 0u64 < x ⇒ (1u64 < x) ≡ false ⇒ x ≡ 1u64 =
  fun x h1 h2 {
    use to_nat_zero; use to_nat_one;
    use lt_nat 0u64 x; use lt_nat 1u64 x;
    let n = to_nat x;
    case n {
      Zero → ✂
      S[p] → case p {
        Zero → use to_nat_inj x 1u64 {}; qed
        S[_] → ✂
      }
    }
  }

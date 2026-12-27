// Search by dichotomy with machine integers.
include lib.bool
include lib.nat
include lib.uint64
include lib.uint64_proofs

type change⟨f⟩ = ∃c, c∈((uint64 | f c ≡ false) | f (c + 1u64) ≡ true)

// The interval has size [n], and the unary [k] is the size of [n].
val rec search : ∀f∈uint64 ⇒ bool, ∀o, ∀k∈nat^o, ∀lo n∈uint64,
                   k ≡ to_nat n ⇒ 0u64 < n ⇒
                   f lo ≡ false ⇒ f (lo + n) ≡ true ⇒ change⟨f⟩ =
  fun f k lo n hk pos h1 h2 {
    if 1u64 < n {
      use half n {};
      let m = n / 2u64;
      use lt_leq m n {};
      use lt_nat m n;
      case k {
        Zero → use lt_nat 0u64 n; use to_nat_zero; ✂
        S[p] →
          if f (lo + m) {
            let k = size S[p] m {};
            search f k lo m {} {} {} {}
          } else {
            let n' = n - m;
            use sub_lt n m {} {}; use sub_pos n m {};
            use lt_nat n' n; use add_sub_assoc lo m n;
            let k = size S[p] n' {};
            search f k (lo + m) n' {} {} {} {}
          }
      }
    } else {
      use is_one n {} {}; lo
    }
  }

val bisect : ∀f∈uint64 ⇒ bool, ∀lo n∈uint64, 0u64 < n ⇒
               f lo ≡ false ⇒ f (lo + n) ≡ true ⇒ change⟨f⟩ =
  fun f lo n pos h1 h2 { let k = to_nat n; search f k lo n {} {} {} {} }

// The integer square root of a number smaller than 2^32.
val square_gt : uint64 ⇒ uint64 ⇒ bool = fun n x { n < x * x }

val test : change⟨square_gt 1000u64⟩ = bisect (square_gt 1000u64) 0u64 100u64 {} {} {}
val result : test ≡ 31u64 = qed
val ¬ bad : test ≡ 32u64 = qed

include lib.bool
include lib.nat

val rec add_assoc1 : ∀m n p∈nat, m + (n + p) ≡ (m + n) + p =
  fun m n p {
    set auto verbose;
    case m {
      Zero → qed
      S[k] → set auto silent; add_assoc1 k n p
    }
  }

// With the proof printed for the first case above.
val rec add_assoc2 : ∀m n p∈nat, m + (n + p) ≡ (m + n) + p =
  fun m n p {
    set auto 0 0 silent;
    case m {
      Zero → let _ = add n p; qed
      S[k] → set auto 0 1 verbose; add_assoc2 k n p
    }
  }

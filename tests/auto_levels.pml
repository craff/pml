include lib.bool
include lib.nat

// The levels are searched and printed.
val leq_zero : ∀m∈nat, 0 ≤ m = fun m { set auto ? ?; qed }

val rec add_assoc : ∀m n p∈nat, m + (n + p) ≡ (m + n) + p =
  fun m n p {
    set auto ? 1;
    case m {
      Zero → qed
      S[k] → add_assoc k n p
    }
  }

// The search stops when other levels are useless.
val ¬ false_goal : ∀x y∈bool, x ≡ y = fun x y { set auto ? ?; qed }

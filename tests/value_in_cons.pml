include lib.nat

// If "S[u]" or "{a = u}" is a value, then u is also a value.
val rec add_assoc_cons : ∀m n p∈nat, m + (n + p) ≡ (m + n) + p =
  fun m n p {
    set auto 0 0;
    case m {
      Zero → let x = n + p; qed
      S[k] →
        let _ = add_assoc_cons k n p;
        let x = n + p; let y = (k + n) + p; let w = k + (n + p);
        let z = S[k+n];
        qed
    }
  }

val rec add_assoc_annot : ∀m n p∈nat, m + (n + p) ≡ (m + n) + p =
  fun m n p {
    set auto 0 0;
    case m {
      Zero → let x = n + p; qed
      S[k] →
        let _ = add_assoc_annot k n p;
        let x = n + p; let y = (k + n) + p; let w = k + (n + p);
        let z : nat = S[k+n];
        qed
    }
  }

val rec add_assoc_nested : ∀m n p∈nat, m + (n + p) ≡ (m + n) + p =
  fun m n p {
    set auto 0 0;
    case m {
      Zero → let x = n + p; qed
      S[k] →
        let _ = add_assoc_nested k n p;
        let x = n + p; let y = (k + n) + p; let w = k + (n + p);
        let z = S[S[k+n]];
        qed
    }
  }

val rec add_assoc_reco : ∀m n p∈nat, m + (n + p) ≡ (m + n) + p =
  fun m n p {
    set auto 0 0;
    case m {
      Zero → let x = n + p; qed
      S[k] →
        let _ = add_assoc_reco k n p;
        let x = n + p; let y = (k + n) + p; let w = k + (n + p);
        let z = {a = k+n, b = n};
        qed
    }
  }

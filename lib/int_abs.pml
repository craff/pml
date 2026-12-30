// The absolute value of an integer is a natural number.
include lib.bool
include lib.nat
include lib.uint64
include lib.nat_proofs
include lib.int
include lib.int_proofs
include lib.int_ring

val rec of_neg : neg ⇒ nat = fun n { case n { Zero → 0 | P[q] → S[of_neg q] } }
val abs : int ⇒ nat = fun n {
  case n { Zero → 0 | S[q] → n | P[q] → S[of_neg q] } }

val abs_nat : ∀n∈nat, abs n ≡ n = fun n { case n { Zero → qed | S[_] → qed } }
val rec of_opp_pos : ∀n∈pos, of_neg (opp_pos n) ≡ n = fun n {
  case n { Zero → qed | S[q] → of_opp_pos q; qed } }
val rec of_opp_neg : ∀n∈neg, opp_neg n ≡ of_neg n = fun n {
  case n { Zero → qed | P[q] → of_opp_neg q; qed } }
val abs_opp : ∀n∈int, abs (opp n) ≡ abs n = fun n {
  case n { Zero → qed | S[q] → of_opp_pos q; qed | P[q] → of_opp_neg q; qed } }

// The operations on the natural numbers are the same ones.
val rec add_nat : ∀m n∈nat, m + n ≡ m +ₙ n = fun m n {
  case m { Zero → qed | S[q] → add_nat q n; case (q +ₙ n) { Zero → qed | S[_] → qed } } }
val rec mul_nat : ∀m n∈nat, m * n ≡ m *ₙ n = fun m n {
  case m {
    Zero → qed
    S[q] → mul_nat q n; add_nat (q *ₙ n) n; add_comm (q *ₙ n) n; qed
  }
}

// A number is its absolute value, or the opposite.
val sign : ∀n∈int, [ Pos of n ≡ abs n ; Neg of n ≡ opp (abs n) ] = fun n {
  case n {
    Zero → Pos
    S[q] → Pos
    P[q] → show opp (abs (opp n)) ≡ opp (opp n) using { of_opp_neg q; qed };
           opp_idempotent n; abs_opp n; Neg
  }
}
val abs_mul : ∀m n∈int, abs (m * n) ≡ abs m *ₙ abs n = fun m n {
  let a = abs m; let b = abs n;
  mul_nat a b; abs_nat (a *ₙ b);
  case sign m {
    Pos → case sign n {
      Pos → qed
      Neg → mul_opp_right a b; abs_opp (a * b); qed
    }
    Neg → case sign n {
      Pos → mul_opp_left a b; abs_opp (a * b); qed
      Neg → mul_opp_left a (opp b); mul_opp_right a b; opp_idempotent (a * b); qed
    }
  }
}

val abs_suc : ∀n∈int, abs (suc n) ≤ₙ S[abs n] = fun n {
  let a = abs n; leq_refl a; succ_leq a a {}; leq_refl S[a];
  case n {
    Zero → qed | S[_] → qed
    P[q] → case q { Zero → qed | P[r] → let c = of_neg r; leq_refl c; succ_leq c c {}; succ_leq c S[c] {}; qed }
  }
}
val abs_pre : ∀n∈int, abs (pre n) ≤ₙ S[abs n] = fun n {
  abs_suc (opp n); opp_pre n; abs_opp (pre n); abs_opp n; qed }

val rec abs_add : ∀m n∈int, abs (m + n) ≤ₙ abs m +ₙ abs n = fun m n {
  let b = abs n;
  case m {
    Zero → leq_refl b
    S[q] → abs_add q n; abs_suc (q + n); abs_nat q;
           leq_trans (abs (suc (q + n))) S[abs (q + n)] S[q +ₙ b] {} {}
    P[q] → abs_add q n; abs_pre (q + n);
           show abs q ≡ of_neg q using (case q { Zero → qed | P[_] → qed });
           leq_trans (abs (pre (q + n))) S[abs (q + n)] S[of_neg q +ₙ b] {} {}
  }
}
val abs_zero : ∀n∈int, abs n ≤ₙ 0 ⇒ n ≡ Zero = fun n h {
  case n {
    Zero → qed
    S[q] → show (S[q] ≤ₙ 0) ≡ false; ✂
    P[q] → let c = of_neg q; show (S[c] ≤ₙ 0) ≡ false; ✂
  }
}

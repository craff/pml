// The integers are a ring, and the absolute value is compatible with the operations.
include lib.int
include lib.int_proofs

val rec mul_zero_right : ∀n∈int, n * Zero ≡ Zero = fun n {
  case n {
    Zero → qed
    S[n] → mul_zero_right n; qed
    P[n] → mul_zero_right n; qed
  }
}
val mul_suc_left : ∀n m∈int, suc n * m ≡ n * m + m = fun n m {
  case n {
    Zero → qed
    S[p] → qed
    P[p] →
      deduce suc n ≡ p;
      deduce n * m ≡ p * m - m;
      sub_associative3 (p * m) Zero m; add_opp (p * m) m;
      show (p * m + opp m) + m ≡ p * m using {
        add_associative (p * m) (opp m) m; add_commutative (opp m) m; add_inv m;
        add_zero_right (p * m) };
      qed
  }
}
val add_swap : ∀a b c∈int, (a + b) + c ≡ (a + c) + b = fun a b c {
  add_associative a b c; add_commutative b c; add_associative a c b; qed }

val mul_pre_left : ∀n m∈int, pre n * m ≡ n * m - m = fun n m {
  case n {
    Zero → qed
    P[p] → qed
    S[p] →
      show (p * m + m) + opp m ≡ p * m using {
        add_associative (p * m) m (opp m); add_inv m; add_zero_right (p * m) };
      qed
  }
}
val rec mul_dist_right : ∀m n p∈int, (m + n) * p ≡ m * p + n * p = fun m n p {
  case m {
    Zero → qed
    S[q] →
      show (m + n) * p
        ≡ (q + n) * p + p by mul_suc_left (q + n) p
        ≡ (q * p + n * p) + p by mul_dist_right q n p
        ≡ (q * p + p) + n * p by add_swap (q * p) (n * p) p
    P[q] →
      show (m + n) * p
        ≡ (q + n) * p + opp p by mul_pre_left (q + n) p
        ≡ (q * p + n * p) + opp p by mul_dist_right q n p
        ≡ (q * p + opp p) + n * p by add_swap (q * p) (n * p) (opp p)
  }
}
val rec mul_dist_left : ∀m n p∈int, m * (n + p) ≡ m * n + m * p = fun m n p {
  case m {
    Zero → qed
    S[q] →
      show m * (n + p)
        ≡ (q * n + q * p) + (n + p) by mul_dist_left q n p
        ≡ ((q * n + q * p) + n) + p by add_associative (q * n + q * p) n p
        ≡ ((q * n + n) + q * p) + p by add_swap (q * n) (q * p) n
        ≡ (q * n + n) + (q * p + p) by add_associative (q * n + n) (q * p) p
    P[q] →
      show m * (n + p)
        ≡ (q * n + q * p) + opp (n + p) by mul_dist_left q n p
        ≡ (q * n + q * p) + (opp n + opp p) by add_opp_opp n p
        ≡ ((q * n + q * p) + opp n) + opp p by add_associative (q * n + q * p) (opp n) (opp p)
        ≡ ((q * n + opp n) + q * p) + opp p by add_swap (q * n) (q * p) (opp n)
        ≡ (q * n + opp n) + (q * p + opp p) by add_associative (q * n + opp n) (q * p) (opp p)
  }
}
val pos_suc : ∀q∈pos, q + p1 ≡ S[q] = fun q {
  add_commutative q p1; case q { Zero → qed | S[_] → qed } }
val neg_pre : ∀q∈neg, q + n1 ≡ P[q] = fun q {
  add_commutative q n1; case q { Zero → qed | P[_] → qed } }
val mul_one_left : ∀n∈int, p1 * n ≡ n = fun n { qed }
val rec mul_one_right : ∀n∈int, n * p1 ≡ n = fun n {
  case n {
    Zero → qed
    S[q] → mul_one_right q; pos_suc q; qed
    P[q] → mul_one_right q; neg_pre q; qed
  }
}
val rec mul_opp_left : ∀m n∈int, opp m * n ≡ opp (m * n) = fun m n {
  show opp m * n + m * n ≡ Zero using {
    mul_dist_right (opp m) m n; add_commutative (opp m) m; add_inv m };
  show opp m * n
    ≡ opp m * n + (m * n + opp (m * n)) by { add_inv (m * n); add_zero_right (opp m * n) }
    ≡ (opp m * n + m * n) + opp (m * n) by add_associative (opp m * n) (m * n) (opp (m * n));
  qed
}
val mul_opp_right : ∀m n∈int, m * opp n ≡ opp (m * n) = fun m n {
  show m * opp n + m * n ≡ Zero using {
    mul_dist_left m (opp n) n; add_commutative (opp n) n; add_inv n; mul_zero_right m };
  show m * opp n
    ≡ m * opp n + (m * n + opp (m * n)) by { add_inv (m * n); add_zero_right (m * opp n) }
    ≡ (m * opp n + m * n) + opp (m * n) by add_associative (m * opp n) (m * n) (opp (m * n));
  qed
}
val rec mul_commutative : ∀m n∈int, m * n ≡ n * m = fun m n {
  case m {
    Zero → mul_zero_right n
    S[q] →
      show n * (q + p1) ≡ n * q + n using { mul_dist_left n q p1; mul_one_right n };
      show q + p1 ≡ m using pos_suc q;
      mul_commutative q n
    P[q] →
      show n * n1 ≡ opp n using { mul_opp_right n p1; mul_one_right n };
      show n * (q + n1) ≡ n * q + opp n using mul_dist_left n q n1;
      show q + n1 ≡ m using neg_pre q;
      mul_commutative q n
  }
}
val rec mul_associative : ∀m n p∈int, (m * n) * p ≡ m * (n * p) = fun m n p {
  case m {
    Zero → qed
    S[q] → mul_dist_right (q * n) n p; mul_associative q n p
    P[q] → mul_dist_right (q * n) (opp n) p; mul_opp_left n p; mul_associative q n p
  }
}

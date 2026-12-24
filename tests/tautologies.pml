include lib.bool

// Tautologies proved by auto alone.

// Transitivity of the implication
val chain8 : ∀x0 x1 x2 x3 x4 x5 x6 x7∈bool,
    (imp (imp x0 x1 && imp x1 x2 && imp x2 x3 && imp x3 x4 && imp x4 x5 &&
     imp x5 x6 && imp x6 x7) (imp x0 x7)) ≡ true =
  fun x0 x1 x2 x3 x4 x5 x6 x7 { set auto 6 0; qed }

// Associativity of xor
val xor5 : ∀x0 x1 x2 x3 x4∈bool,
    (eq (xor (xor (xor (xor (x0) x1) x2) x3) x4) (xor x0 (xor x1 (xor x2 (xor
     x3 (x4)))))) ≡ true =
  fun x0 x1 x2 x3 x4 { set auto 4 0; qed }

// Pigeonhole principle: 3 pigeons in 2 holes
val php2 : ∀p00 p01 p10 p11 p20 p21∈bool,
    (not ((p00 || p01) && (p10 || p11) && (p20 || p21) && not (p00 && p10) &&
     not (p00 && p20) && not (p10 && p20) && not (p01 && p11) && not (p01 &&
     p21) && not (p11 && p21))) ≡ true =
  fun p00 p01 p10 p11 p20 p21 { set auto 2 0; qed }

// Pigeonhole principle: 4 pigeons in 3 holes
val php3 : ∀p00 p01 p02 p10 p11 p12 p20 p21 p22 p30 p31 p32∈bool,
    (not ((p00 || p01 || p02) && (p10 || p11 || p12) && (p20 || p21 || p22)
     && (p30 || p31 || p32) && not (p00 && p10) && not (p00 && p20) && not
     (p00 && p30) && not (p10 && p20) && not (p10 && p30) && not (p20 && p30)
     && not (p01 && p11) && not (p01 && p21) && not (p01 && p31) && not (p11
     && p21) && not (p11 && p31) && not (p21 && p31) && not (p02 && p12) &&
     not (p02 && p22) && not (p02 && p32) && not (p12 && p22) && not (p12 &&
     p32) && not (p22 && p32))) ≡ true =
  fun p00 p01 p02 p10 p11 p12 p20 p21 p22 p30 p31 p32 { set auto 7 0; qed }

// The variables ui are useless
val junk4 : ∀u0 u1 u2 u3 a b∈bool,
    (imp ((u0 || not u0 || a) && (u1 || not u1 || a) && (u2 || not u2 || a)
     && (u3 || not u3 || a) && imp a b && a) b) ≡ true =
  fun u0 u1 u2 u3 a b { set auto 4 0; qed }

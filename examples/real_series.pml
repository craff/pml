include lib.stream
include examples.reals
include lib.int

// Series: big_average x is Σₖ xₖ / 2ᵏ⁺¹, so we can compute any series whose terms
// decrease fast enough. The terms are computed one from the other with ratio. The cost
// for n digits of e or π is n³, because integers are unary.

// ratio p q x = (p/q) * x, if 0 < 2p ≤ q. We compute (r + p x) / q, where r is the
// carry, with |r| ≤ q - p.
val rec ratio_aux : int ⇒ int ⇒ int ⇒ man ⇒ man = fun p q r x { lazy {
  let { hd = d, tl = x } = force x;
  let r = r + r + (case d { P → opp p | Z → p0 | S → p });
  if gt r (q - p) { { hd = S, tl = ratio_aux p q (r - q) x } }
  else {
    if lt r (p - q) { { hd = P, tl = ratio_aux p q (r + q) x } }
    else { { hd = Z, tl = ratio_aux p q r x } }
  }
} }
val ratio : int ⇒ int ⇒ man ⇒ man = fun p q x { ratio_aux p q p0 x }

// The stream x/k, x/k(k+1), x/k(k+1)(k+2), ...
val rec inv_facts : int ⇒ man ⇒ stream⟨man⟩ = fun k x { lazy {
  let x = ratio p1 k x;
  { hd = x, tl = inv_facts (suc k) x }
} }

// exp(1/2)/2 = Σₖ (1/k!) / 2ᵏ⁺¹
val half_sqrt_e : man =
  big_average (cons man1 (cons man1 (inv_facts p2 man1)))

// e/4
val quarter_e : man = mul_man half_sqrt_e half_sqrt_e

// The stream  x/k, 0, -r x/(k+2), 0, r² x/(k+4), ... with r = p/q.
val rec arctan_aux : int ⇒ int ⇒ int ⇒ man ⇒ stream⟨man⟩ = fun p q k x { lazy {
  { hd = ratio p1 k x
  , tl = cons man0 (arctan_aux p q (k + p2) (opp_man (ratio p q x))) }
} }

// arctan(1/2) = Σₖ (-1)ᵏ / (2k+1) / 2²ᵏ⁺¹
val rec inv_odds : int ⇒ man ⇒ stream⟨man⟩ = fun k x { lazy {
  { hd = ratio p1 k x, tl = cons man0 (inv_odds (k + p2) (opp_man x)) }
} }
val arctan_half : man =
  big_average (cons man1 (cons man0 (inv_odds p3 mann1)))

// arctan(1/7) = Σₖ (-1)ᵏ (2/7)²ᵏ⁺¹ / (2k+1) / 2²ᵏ⁺¹
val p7 : int = p5 + p2
val arctan_7th : man =
  let x = ratio p2 p7 man1;
  let q = p7 * p7;
  big_average (cons x (cons man0 (arctan_aux p4 q p3 (opp_man (ratio p4 q x)))))

// π/16 = (arctan(1/2) - arctan(1/7)/2) / 2
val pi_16th : man =
  average arctan_half (opp_man (cons Z arctan_7th))

close quarter_e pi_16th
val test : {} = print_man 20 quarter_e; print " = e/4\n"
val test : {} = print_man 20 pi_16th; print " = π/16\n"

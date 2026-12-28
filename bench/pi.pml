// π with parallel computations. The terms of the series of arctan(1/2) are independent.
// Those of arctan(1/7) need the previous power of 2/7, so everything is computed by
// blocks of digits.
include lib.stream
include examples.reals
include lib.int
include examples.real_series

// The next odd number, before + becomes the addition of natural numbers.
val next : int ⇒ int = fun k { k + p2 }
include lib.nat

// Compute the m first digits of x by blocks of size digits: each block is a task that
// starts the next one, so another task can use the first blocks before the end. n is the
// number of digits that remain in the current block.
val size : nat = 100
val rec blocks : nat ⇒ nat ⇒ man ⇒ man = fun n m x {
  case m {
    0    → x
    S[m] →
      case n {
        0    → parallel { force (blocks size m x) }
        S[n] → let c = force x; let tl = blocks n m c.tl; lazy { { hd = c.hd, tl = tl } }
      }
  }
}

// Start the computation of the terms needed to have the n first digits of big_average:
// each term is used with three digits less than the previous one.
val rec tasks : nat ⇒ stream⟨man⟩ ⇒ stream⟨man⟩ = fun n s {
  case n {
    0    → s
    S[n] →
      let c = force s;
      let x = blocks 0 (3 * n + 3) c.hd;
      let s = tasks n c.tl;
      lazy { { hd = x, tl = s } }
  }
}

val arctan_half : nat ⇒ man = fun n {
  big_average (tasks n (cons man1 (cons man0 (inv_odds p3 mann1))))
}

// The same stream as arctan_aux, but each power is computed by blocks from the previous
// one, with six digits less.
val rec arctan_blocks : nat ⇒ int ⇒ int ⇒ int ⇒ man ⇒ stream⟨man⟩ = fun m p q k x {
  lazy {
    let y = blocks 0 m (opp_man (ratio p q x));
    { hd = ratio p1 k x, tl = cons man0 (arctan_blocks (m - 6) p q (next k) y) }
  }
}
val arctan_7th : nat ⇒ man = fun n {
  let m = 3 * n;
  let x = blocks 0 m (ratio p2 p7 man1);
  let q = p7 * p7;
  let y = blocks 0 m (opp_man (ratio p4 q x));
  big_average (tasks n (cons x (cons man0 (arctan_blocks m p4 q p3 y))))
}
val pi_16th : nat ⇒ man = fun n {
  let x = blocks 0 n (arctan_half n);
  let y = blocks 0 n (arctan_7th n);
  average x (opp_man (cons Z y))
}
close blocks tasks arctan_half arctan_7th pi_16th
val main : {} = print_man 600 (pi_16th 602); print "\n"

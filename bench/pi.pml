// π with parallel computations. The terms of the series of arctan are independent, and
// computing them costs more than their average.
include lib.stream
include examples.reals
include lib.int
include examples.real_series
include lib.nat

// Compute n digits.
val rec ahead : nat ⇒ man ⇒ man = fun n x {
  case n { 0 → x | S[p] → let c = force x; let _ = ahead p c.tl; x }
}

// The type parallel⟨a⟩ is included in lazy⟨a⟩, so the task is itself a real number.
val task : nat ⇒ man ⇒ man = fun n x { parallel { force (ahead n x) } }

// Start the computation of the terms needed to have the n first digits of big_average:
// each term is used with three digits less than the previous one.
val rec tasks : nat ⇒ stream⟨man⟩ ⇒ stream⟨man⟩ = fun n s {
  case n {
    0    → s
    S[n] →
      let c = force s;
      let x = task (3 * n + 3) c.hd;
      let s = tasks n c.tl;
      lazy { { hd = x, tl = s } }
  }
}

val arctan_half : nat ⇒ man = fun n {
  big_average (tasks n (cons man1 (cons man0 (inv_odds p3 mann1))))
}
val arctan_7th : nat ⇒ man = fun n {
  let x = ratio p2 p7 man1;
  let q = p7 * p7;
  let s = cons x (cons man0 (arctan_aux p4 q p3 (opp_man (ratio p4 q x))));
  big_average (tasks n s)
}
val pi_16th : nat ⇒ man = fun n {
  let y = parallel { force (ahead n (arctan_7th n)) };
  average (arctan_half n) (opp_man (cons Z y))
}
close ahead tasks arctan_half arctan_7th pi_16th
val main : {} = print_man 600 (pi_16th 602); print "\n"

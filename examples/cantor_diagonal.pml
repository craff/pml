include lib.nat

// Cantor's diagonal argument
type bot = ∀x,x

val rec lem : ∀n, n∈ nat | n ≡ S[n] → bot =
  fun n {  ✂  }

// Cantor diagonal argument for pure arrow
val diag : ∀idx ∈(nat ⇒ (nat ⇒ nat)),
             (∀f∈(nat ⇒ nat), ∃m, m∈nat | idx m ≡ f) ⇒ bot =
  fun idx xdi {
    let f : nat ⇒ nat = fun n { S[idx n n] };
    let m = xdi f;
    deduce idx m ≡ f;
    let x = f m;
    ✂
  }

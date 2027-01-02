include lib.nat
include lib.bool
include lib.list

// [update r t] is the same as [t], but the compiler must write it in the block of [r].
type r = { a : bool; b : bool }
val rec lem : ∀x∈bool, not (not x) ≡ x = fun x { if x { qed } else { qed } }

// The proofs can use the old record after the update: they are erased.
val change : ∀x∈r, ∃y∈r, not y.a ≡ x.a = fun x {
  let y = update x {a = not x.a, b = x.b};
  show not y.a ≡ not (not x.a) ≡ x.a using lem x.a;
  use lem x.a;
  (y, {})
}
val rec changes : nat ⇒ r ⇒ r = fun n x {
  case n { 0 → x | S[n] → changes n (change x).1 }
}

// The old blocks of the list contain young values.
val rec flip : list⟨list⟨bool⟩⟩ ⇒ list⟨list⟨bool⟩⟩ = fun l {
  case l { [] → [] | x::l' → let y = map not x; let m = flip l'; update l (y :: m) }
}
val rec flips : nat ⇒ list⟨list⟨bool⟩⟩ ⇒ list⟨list⟨bool⟩⟩ = fun n l {
  case n { 0 → l | S[n] → flips n (flip l) }
}
val rec bits : nat ⇒ bool ⇒ list⟨bool⟩ = fun n b {
  case n { 0 → [] | S[n] → b :: bits n (not b) }
}
val rec lines : nat ⇒ list⟨list⟨bool⟩⟩ = fun n {
  case n { 0 → [] | S[p] → bits n true :: lines p }
}

close bits
type rec tree = [ E ; N of { l : tree; x : nat; r : tree } ]
val rec insert : nat ⇒ tree ⇒ tree = fun x t {
  case t {
    // the GC often starts here, with the older nodes in the stack
    E    → case bits 40 true { [] → E | b::_ → if b { N[{l = E, x, r = E}] } else { E } }
    N[c] →
      if leq x c.x { let l = insert x c.l; N[update c {l, x = c.x, r = c.r}] }
      else { let r = insert x c.r; N[update c {l = c.l, x = c.x, r}] }
  }
}
val rec fill : nat ⇒ nat ⇒ tree ⇒ tree = fun n x t {
  case n { 0 → t | S[n] → fill n ((x * 3 + 2) % 17) (insert x t) }
}
val rec sum : tree ⇒ nat = fun t {
  case t { E → 0 | N[c] → (3 * sum c.l + c.x + 5 * sum c.r) % 23 }
}
val rec trues : list⟨list⟨bool⟩⟩ ⇒ nat = fun l {
  case l {
    []   → 0
    x::l → case x { [] → trues l | b::_ → if b { S[trues l] } else { trues l } }
  }
}
close changes flips lines insert fill sum trues

val test : nat ⇒ nat = fun n {
  let x = changes n {a = true, b = false};
  let t = sum (fill 20 n E);
  let l = trues (flips n (lines 9));
  if x.a { t + l } else { t + 2 * l }
}
val main : {} = println_nat (test 6); println_nat (test 7)

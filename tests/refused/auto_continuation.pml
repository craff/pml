// The search of proofs names [c 3], which has no value: it is not executed, so nobody jumps.
include lib.nat
include lib.bool
type bot = ∀x:ο, x
type pack = ∃h:ι, { h : h∈({} ⇒ bool) ; p : {} ⇒ h {} ≡ false }
val neg : bool ⇒ bool = fun b { if b { false } else { true } }
type em2 = [ L of nat ; R of ∃c∈(nat → bot), ({} | neg (c 3) ≡ neg (c 4)) ]
val exm2 : {} → em2 = fun u { save k { let c : nat → bot = fun n { restore k L[0] }; R[(c, {})] } }
val lem : ∀w∈bool, ∀c∈(nat → (bool | w ≡ true)), ({} | neg (c 3) ≡ neg (c 4)) → ({} | w ≡ true) = fun w c e { {} }
val p : {} ⇒ pack = fun u { delim { case exm2 {} {
  L[n] → { h = fun u { false }, p = fun u { qed } }
| R[c] → let (c,e) = c; let r : ({} | false ≡ true) = lem false c e; { h = fun u { true }, p = fun u { ✂ } } } } }
val lemma : ∀r∈pack, r.h {} ≡ false = fun r { r.p {} }
val test : pack ⇒ bool = fun r { r.h {} }
val lem2 : ∀r∈pack, test r ≡ false = fun r { use lemma r; qed }
val l1 : test (p {}) ≡ false = let r = p {}; use lem2 r; qed
val l2 : (try_eval (test (p {}))) ≡ true = qed
val l4 : test (p {}) ≡ true = l2
val absurd : ∀x:ο, x = use l1; use l4; ✂

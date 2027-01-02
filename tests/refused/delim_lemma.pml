// [f] may use a continuation: it is not equal to a total function.
include lib.nat
include lib.bool
type bot = ∀x:ο, x
// The lemma of cantor_diagonal, for bot instead of nat
val lem : ∀f∈(nat → bot), ∃g∈(nat ⇒ bot), ∀n∈nat, f n ≡ g n =
  fun f { let g : nat ⇒ bot = fun n { delim {f n} }; (g, fun n { let p = delim {f n}; qed }) }
type em = [ L of nat ; R of nat → bot ]
val exm : {} → em = fun u { save k { R[fun n { restore k L[n] }] } }
val is_r : em ⇒ bool = fun y { case y { L[_] → false | R[_] → true } }
val g : ∀y∈em, is_r y ≡ false = fun y { case y { L[n] → {} | R[c] → (lem c).1 3 } }
type pack = ∃h:ι, { h : h∈({} ⇒ bool) ; p : {} ⇒ h {} ≡ false }
val p : {} ⇒ pack = fun u { delim { let x = exm {}; let h : {} ⇒ bool = fun u { is_r x };
   { h = h, p = fun u { use g x; qed } } } }
val lemma : ∀r∈pack, r.h {} ≡ false = fun r { r.p {} }
val test : pack ⇒ bool = fun r { r.h {} }
val lem2 : ∀r∈pack, test r ≡ false = fun r { use lemma r; qed }
val l1 : test (p {}) ≡ false = let r = p {}; use lem2 r; qed
val l2 : (try_eval (test (p {}))) ≡ true = qed
val l4 : test (p {}) ≡ true = l2
val bad : ∀x:ο, x = use l1; use l4; ✂

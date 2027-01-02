// The delim of [g] calls a continuation that was taken outside of it, by the one of [p].
include lib.nat
include lib.bool
type em = [ L of nat ; R of nat → ∀x:ο, x ]
val exm : {} → em = fun u { save k { R[fun n { restore k L[n] }] } }
val is_r : em ⇒ bool = fun y { case y { L[_] → false | R[_] → true } }
type pack = ∃h:ι, { h : h∈({} ⇒ bool) ; p : {} ⇒ h {} ≡ false }
val g : ∀y∈em, is_r y ≡ false = fun y { delim { case y { L[n] → {} | R[c] → c 3 } } }
val p : {} ⇒ pack = fun u { delim { let x = exm {}; let h : {} ⇒ bool = fun u { is_r x };
   { h = h, p = fun u { use g x; qed } } } }
val lemma : ∀r∈pack, r.h {} ≡ false = fun r { r.p {} }
val test : pack ⇒ bool = fun r { r.h {} }
val lem2 : ∀r∈pack, test r ≡ false = fun r { use lemma r; qed }
val l1 : test (p {}) ≡ false = let r = p {}; use lem2 r; qed
val l2 : (try_eval (test (p {}))) ≡ true = qed
val l4 : test (p {}) ≡ true = l2
val bad : ∀x:ο, x = use l1; use l4; ✂

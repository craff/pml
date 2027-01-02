// The search of proofs uses the continuation of outside.
include lib.nat
include lib.bool
type bot = ∀x:ο, x
type any = ∃b:ο, b
val neg : bool ⇒ bool = fun b { if b { false } else { true } }
val lem : ∀w∈bool, ∀c∈(nat → (bool | w ≡ true)), ({} | neg (c 3) ≡ neg (c 4)) ⇒ ({} | w ≡ true) =
  fun w c _ { delim { {} } }
type em = [ L of nat ; R of ∃c∈(nat → bot), ({} | neg (c 3) ≡ neg (c 4)) ]
val exm : {} → em = fun u { save k { let c : nat → bot = fun n { restore k L[0] }; R[(c, {})] } }
val is_r : em ⇒ bool = fun y { case y { L[_] → false | R[_] → true } }
val g : ∀y∈em, is_r y ≡ false = fun y { case y { L[n] → {} | R[c] → let (c,e) = c; use lem false c e; ✂ } }
type pack = ∃h:ι, { h : h∈({} ⇒ bool) ; p : {} ⇒ h {} ≡ false }
val p : {} ⇒ pack = fun u { delim { let x = exm {}; let h : {} ⇒ bool = fun u { is_r x };
   { h = h, p = fun u { use g x; qed } } } }
val lemma : ∀r∈pack, r.h {} ≡ false = fun r { r.p {} }
val test : pack ⇒ bool = fun r { r.h {} }
val lem2 : ∀r∈pack, test r ≡ false = fun r { use lemma r; qed }
val l1 : test (p {}) ≡ false = let r = p {}; use lem2 r; qed
val l2 : (try_eval (test (p {}))) ≡ true = qed
val l4 : test (p {}) ≡ true = l2
val absurd : ∀x:ο, x = use l1; use l4; ✂

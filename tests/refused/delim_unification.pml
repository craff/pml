// The same with a unification variable that is known later.
include lib.nat
include lib.bool
type any = ∃b:ο, b
type bot = ∀x:ο, x
type em = [ L of nat ; R of nat → bot ]
val exm : {} → em = fun u { save k { R[fun n { restore k L[n] }] } }
val is_r : em ⇒ bool = fun y { case y { L[_] → false | R[_] → true } }
def i⟨x:ι⟩ : ι = x
type ph⟨x:ι⟩ = [A of {} ; B of x∈any]
val call : (nat → bot) ⇒ bot = fun c {
  let z : ph⟨c⟩ = A[{}];
  let x:ι such that _ : bot;
  delim { let b:ο such that z : ph⟨x⟩; i⟨x⟩ 3 } }
val g : ∀y∈em, is_r y ≡ false = fun y { case y { L[n] → {} | R[c] → call c } }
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
val boom : nat = absurd

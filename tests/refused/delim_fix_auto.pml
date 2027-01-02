// The same, with the search of proofs.
include lib.nat
include lib.bool
type any = ∃b:ο, b
type bot = ∀x:ο, x
type em = [ L of nat ; R of nat → bot ]
val exm : {} → em = fun u { save k { R[fun n { restore k L[n] }] } }
val is_r : em ⇒ bool = fun y { case y { L[_] → false | R[_] → true } }
def i⟨x:ι⟩ : ι = x
type pack = ∃h:ι, { h : h∈({} ⇒ bool) ; p : {} ⇒ h {} ≡ false }
val neg : bool ⇒ bool = fun b { if b { false } else { true } }
type t⟨w:ι⟩ = [ A of ({} | w ≡ true) ; B of {} ⇒ ({} | w ≡ true) ]
val lem : ∀w∈bool, ∀c∈(nat → (bool | w ≡ true)), ({} | neg (c 3) ≡ neg (c 4)) → t⟨w⟩ =
  fun w c e { (fix f { fun n { case n {
    Zero → A[{}]
  | S[m] → B[fun u { delim { case f m { A[b] → b | B[q] → q {} } } }] } } } : nat → t⟨w⟩) 1 }
type em2 = [ L of nat ; R of ∃c∈(nat → bot), ({} | neg (c 3) ≡ neg (c 4)) ]
val exm2 : {} → em2 = fun u { save k { let c : nat → bot = fun n { restore k L[0] }; R[(c, {})] } }
val p : {} ⇒ pack = fun u { delim { case exm2 {} {
  L[n] → { h = fun u { false }, p = fun u { qed } }
| R[c] → let (c,e) = c; case lem false c e { A[b] → { h = fun u { false }, p = fun u { qed } }
  | B[q] → { h = fun u { true }, p = fun u { q {}; qed } } } } } }
val lemma : ∀r∈pack, r.h {} ≡ false = fun r { r.p {} }
val test : pack ⇒ bool = fun r { r.h {} }
val lem2 : ∀r∈pack, test r ≡ false = fun r { use lemma r; qed }
val l1 : test (p {}) ≡ false = let r = p {}; use lem2 r; qed
val l2 : (try_eval (test (p {}))) ≡ true = qed
val l4 : test (p {}) ≡ true = l2
val absurd : ∀x:ο, x = use l1; use l4; ✂

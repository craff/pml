// The recursive function is typed outside of the delim, with a subtyping hypothesis.
include lib.nat
include lib.bool
type any = ∃b:ο, b
type bot = ∀x:ο, x
type em = [ L of nat ; R of nat → bot ]
val exm : {} → em = fun u { save k { R[fun n { restore k L[n] }] } }
val is_r : em ⇒ bool = fun y { case y { L[_] → false | R[_] → true } }
def i⟨x:ι⟩ : ι = x
type pack = ∃h:ι, { h : h∈({} ⇒ bool) ; p : {} ⇒ h {} ≡ false }
type t = [ A of bot ; B of {} ⇒ bot ]
val f : (nat → bot) → t = fun c {
  let z : any = c;
  check (fun x { c }) : z∈any ⊂ (nat → bot);
  let f : nat → t = fix f { fun n { case n {
    Zero → let y : z∈any = z; let y : nat → bot = y; A[y 3]
  | S[m] → B[fun u { delim { case f m { A[b] → b | B[q] → q {} } } }] } } };
  f 1 }
val p : {} ⇒ pack = fun u { delim { case exm {} {
  L[n] → { h = fun u { false }, p = fun u { qed } }
| R[c] → case f c { A[b] → b
  | B[q] → { h = fun u { true }, p = fun u { q {} } } } } } }
val lemma : ∀r∈pack, r.h {} ≡ false = fun r { r.p {} }
val test : pack ⇒ bool = fun r { r.h {} }
val lem2 : ∀r∈pack, test r ≡ false = fun r { use lemma r; qed }
val l1 : test (p {}) ≡ false = let r = p {}; use lem2 r; qed
val l2 : (try_eval (test (p {}))) ≡ true = qed
val l4 : test (p {}) ≡ true = l2
val absurd : ∀x:ο, x = use l1; use l4; ✂

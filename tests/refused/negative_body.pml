// The bodies are included, but [f1] is also at the left of an arrow: the types are not.
include lib.nat
type opt⟨a⟩ = [ N ; Y of a ]
type rec f1⟨c:ο,b:ο⟩ = [ Z ; S of f1⟨c,b⟩ × (f1⟨c,b⟩ ⇒ c) × (f1⟨c,b⟩ ⇒ b) ]
val w : ∀o:κ, f1⟨opt⟨nat^o⟩,opt⟨nat^o⟩⟩ ⇒ f1⟨opt⟨nat⟩,opt⟨nat^o⟩⟩ = fun x { x }
val c : ∀o:κ, {} ⇒ f1⟨opt⟨nat^o⟩,opt⟨nat^o⟩⟩ = fun u {
  S[(S[(Z, (fun _ { N }), (fun _ { N }))], (fun _ { N }),
     (fun s { case s { Z → N | S[r] → let (a,h,k) = r; h Z } }))] }
val cast : ∀o:κ, nat ⇒ opt⟨nat^o⟩ = fun n {
  let o such that _ : opt⟨nat^o⟩;
  case (w (c {} : f1⟨opt⟨nat^o⟩,opt⟨nat^o⟩⟩) : f1⟨opt⟨nat⟩,opt⟨nat^o⟩⟩) {
    Z → N
  | S[r] → let (x,h,k) = r;
      case x { Z → N | S[q] → let (x2,h2,k2) = q; k S[(x2, (fun _ { Y[n] }), k2)] } } }
val cast1 : cast 1 ≡ Y[1] = qed
val rec f : ∀o:κ, ∀n∈nat^o, (n ≡ 1) ⇒ 0 ≡ 1 = fun n h {
  case n { Zero → ✂ | S[p] →
    let o2 such that p : nat^o2;
    case (cast 1 : opt⟨nat^o2⟩) { N → ✂ | Y[m] → f (m : nat^o2) {} } } }
val bad : ∀x:ο, x = use f 1 {}; ✂

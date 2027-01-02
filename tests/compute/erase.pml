include lib.nat
include lib.bool

// The proofs are only used for the termination: they are not computed.
type rec mach = [Z ; D of mach]
val rec abs : mach ⇒ nat = fun c { case c { Z → 0 | D[c] → S[abs c] } }
val pr : nat ⇒ nat = fun n { case n { 0 → 0 | S[p] → p } }
val pos : nat ⇒ bool = fun n { case n { 0 → false | S[_] → true } }
val abs_pos : ∀c∈mach, pos (abs D[c]) ≡ true = fun c { let _ = abs c; qed }
val abs_pr : ∀c∈mach, pr (abs D[c]) ≡ abs c = fun c { let _ = abs c; qed }
val rec mk : nat ⇒ mach = fun n { case n { 0 → Z | S[n] → D[mk n] } }

val rec twice : ∀o, ∀n∈nat^o, ∀c:ι, c∈mach | abs c ≡ n ⇒ nat ⇒ nat = fun n c acc {
  case c {
    Z    → acc
    D[c] → use abs_pos c; use abs_pr c;
           case n { 0 → ✂ | S[n] → twice n c S[S[acc]] }
  }
}

// The same thing with a record: it is replaced by its field [c].
type num⟨o⟩ = ∃x y:ι, {c : x∈mach ; n : y∈nat^o} | abs x ≡ y

val rec twice_num : ∀o, num⟨o⟩ ⇒ nat ⇒ nat = fun r acc {
  let c = r.c; let n = r.n;
  case c {
    Z    → acc
    D[c] → use abs_pos c; use abs_pr c;
           case n { 0 → ✂ | S[n] → twice_num {c = c, n = n} S[S[acc]] }
  }
}
val rec make : nat ⇒ num⟨∞⟩ = fun n {
  case n { 0 → {c = Z, n = 0} | S[p] → let r = make p; {c = D[r.c], n = S[r.n]} }
}

// The proof is lazy.
type lnum⟨o⟩ = ∃x:ι, {c : x∈mach ; n : lazy⟨∃y:ι, y∈nat^o | abs x ≡ y⟩}

val to_lnum : mach ⇒ lnum⟨∞⟩ = fun c { {c = c, n = lazy { abs c }} }

val rec twice_lnum : ∀o, lnum⟨o⟩ ⇒ nat ⇒ nat = fun r acc {
  let c = r.c;
  let o, x such that r : {c : x∈mach ; n : lazy⟨∃y:ι, y∈nat^o | abs x ≡ y⟩};
  let n : ∃y:ι, y∈nat^o | abs x ≡ y = force r.n;
  case c {
    Z    → acc
    D[d] → use abs_pos d; use abs_pr d;
           case n { 0 → ✂ | S[m] → twice_lnum {c = d, n = lazy { m }} S[S[acc]] }
  }
}

// Records with one field: a function that uses itself, and one in a constructor.
type box = {f : nat ⇒ nat}
val add_box : nat ⇒ box = fun k { {f = fun x { x + k }} }
val use_box : [None ; Some of box] ⇒ nat = fun o { case o { None → 0 | Some[b] → b.f 1 } }
// The same function reads records of different sizes.
val two : {a : nat; b : nat} = {a = 1, b = 2}
val get : {a : nat ; ⋯} ⇒ nat = fun r { r.a }

val main : {} =
  println_nat (twice (abs (mk 5)) (mk 5) 0);
  println_nat (twice_num (make 5) 0);
  println_nat (twice_lnum (to_lnum (mk 5)) 0);
  println_nat (use_box Some[add_box 2]); println_nat (use_box None);
  println_nat (get two); println_nat (get {a = 3}); println_nat two.b

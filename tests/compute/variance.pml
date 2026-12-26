// The flow through the parameters of types must follow their variance.
include lib.nat
include lib.list

// The parameter of a recursive type is contravariant.
type rec cons⟨a⟩ = [ N ; C of { f : a ⇒ nat ; n : cons⟨a⟩ } ]
val c : cons⟨nat ⇒ nat⟩ = C[{ f = fun g { g 1 }, n = N }]
val app : cons⟨nat ⇒ nat⟩ ⇒ nat = fun c {
  case c { N → 0 | C[r] → r.f (fun q { q + 1 }) }
}
val t1 : {} = println_nat (app c)

// The variance of f is unknown in both.
type contra⟨a⟩ = a ⇒ nat
type two⟨f:ο→ο⟩ = { get : {} ⇒ f⟨nat ⇒ nat⟩ ; put : f⟨nat ⇒ nat⟩ ⇒ nat }
val both : ∀f:ο→ο, two⟨f⟩ ⇒ nat = fun r { r.put (r.get {}) }
val r : two⟨contra⟩ = { get = fun _ { fun g { g 1 } }, put = fun h { h (fun q { q + 1 }) } }
val t2 : {} = println_nat (both r)

// The list e0 is shared by two folds: this must not link f1 and f2.
val l : list⟨nat⟩ = 1 :: 2 :: []
val e0 : list⟨nat ⇒ nat⟩ = (fun z { z }) :: []
val ap : list⟨nat ⇒ nat⟩ ⇒ nat ⇒ nat = fun l n { case l { [] → n | f::_ → f n } }
val f1 : list⟨nat ⇒ nat⟩ = fold_left (fun acc x { (fun ya { ya + x }) :: acc }) e0 l
val f2 : list⟨nat ⇒ nat⟩ = fold_left (fun acc x { (fun yb { yb * x }) :: acc }) e0 l
val t3 : {} = println_nat (ap f1 1)
val t4 : {} = println_nat (ap f2 3)

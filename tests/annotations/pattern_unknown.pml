// ERROR: The other constructors are not known
include lib.nat
type t = [ A of nat ; B ]
type u = [ A of nat ; C ]
val f : t ⇒ nat = fun x { case x { A[S[n]] → n | _ → 0 } }

// The same with a term that loops, in a total function.
include lib.bool
type bot = ∀x:ο, x
val rec w : {} ⇏ bot = fun x { w x }
val g : {} ⇒ bool = fun _ { delim { save k { check (delim { restore k true }) for (w {}) } } }
val main : bool = g {}

// The type of [restore k true] says nothing about [w {}], which loops.
include lib.bool
type bot = ∀x:ο, x
val rec w : {} ⇏ bot = fun x { w x }
val g : {} ⇒ bool = fun _ { delim { save k { check (restore k true) for (w {}) } } }
val main : bool = g {}

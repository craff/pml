// The same with a value that is not a boolean.
include lib.bool
type bot = ∀x:ο, x
val g : {} ⇒ bool = fun _ { delim { save k { check (restore k true) for {} } } }
val main : bool = if g {} { true } else { false }

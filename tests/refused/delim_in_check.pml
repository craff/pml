// The inner [delim] calls a continuation of outside: nothing says that [g] is a boolean.
include lib.nat
val g : {} ⇒ bool = fun _ { delim { save k { check (delim { restore k true }) for 3 } } }
val main : bool = if g {} { true } else { false }

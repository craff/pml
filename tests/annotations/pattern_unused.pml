// ERROR: This line is never chosen
include lib.nat
include lib.option
val f : option⟨option⟨nat⟩⟩ ⇒ nat = fun o { case o { Some[Some[n]] → n | Some[_] → 0 | None → 1 | _ → 2 } }

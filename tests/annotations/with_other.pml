// ERROR: The other fields are not known
include lib.nat
type large = { low : nat ; high : nat }
val lower : large ⇒ large = fun r { { (r : large) with middle = 0 } }

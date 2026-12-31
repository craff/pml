// ERROR: The other fields are not known
include lib.nat
type small = { low : nat }
type large = { low : nat ; high : nat }
val lower : large ⇒ large = fun r { { r with low = 0 } }

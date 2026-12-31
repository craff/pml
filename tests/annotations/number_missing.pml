// ERROR: There is no line for the other numbers
include lib.nat
include lib.uint64
val f : uint64 ⇒ nat = fun n { case n { 0u64 → 1 | 1u64 → 2 } }

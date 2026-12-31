// A disjunction is a condition: its type is not only the one of its first case.
include lib.bool
include lib.uint64

val far : uint64 ⇒ uint64 ⇒ bool = fun a b { if a + 10u64 < b || b + 10u64 < a { true } else { false } }
val say : bool ⇒ {} = fun b { if b { print "yes\n" } else { print "no\n" } }
val main : {} = say (far 3u64 5u64); say (far 3u64 15u64); say (far 15u64 3u64)

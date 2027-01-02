// A continuation that allocates, called by a function that does not.
include lib.bool
include lib.nat
include lib.uint64
val _ : {} = let n : uint64 = delim { save k { restore k 3u64 } }; println_nat (to_nat n)

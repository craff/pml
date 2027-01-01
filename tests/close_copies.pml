// [close] also counts for the definitions of the other files: [length] is written with [array_size] in lib/string.pml.
include lib.uint64
include lib.array
include lib.index
include lib.array_ops
include lib.string
close array_size
val same : ∀s∈str, length s ≡ array_size index_u64 s = fun s { qed }

// ERROR: is read after
// The two arrays of a copy can not be the same one: the old elements are needed.
include lib.uint64
include lib.array
include lib.index
include lib.array_blit
val shift_all : array⟨uint64,uint64⟩ ⇒ array⟨uint64,uint64⟩ = fun t {
  array_blit index_u64 index_u64 t 0u64 t 1u64 4u64 }
close shift_all
val r : array⟨uint64,uint64⟩ = shift_all (array_make 0u64 5u64 1u64)
val _ : {} = if array_get r 2u64 =? 1u64 { print "1\n" } else { print "0\n" }

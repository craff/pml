// Fields that are read before and after a GC: LLVM must not keep their address.
include lib.bool
include lib.nat
include lib.uint64
include lib.array
include tests.compute.print
val set_succ : ∀t∈array⟨uint64,nat⟩, index⟨uint64,t⟩ ⇒ nat ⇒ array⟨uint64,nat⟩ =
  fun t i x { array_set t i S[x] }
val rec fill : nat ⇒ array⟨uint64,nat⟩ ⇒ uint64 ⇒ nat ⇒ array⟨uint64,nat⟩ = fun k t i x {
  case k { Zero → t
         | S[k] → let j = i % 4u64 + 1u64;
                  fill k (if inside t j { set_succ t j x } else { t }) (i + 1u64) x }
}
val rec sum : nat ⇒ array⟨uint64,nat⟩ ⇒ uint64 ⇒ nat = fun k t i {
  case k { Zero → 0 | S[k] → if inside t i { array_get t i +ₙ sum k t (i + 1u64) } else { 0 } }
}
val _ : {} = println_nat (sum 9 (fill 300 (array_make 1u64 4u64 0) 1u64 1) 1u64)

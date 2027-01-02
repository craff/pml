// Recursion on machine integers.
include lib.bool
include lib.nat
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order

// A machine integer with its size, for the termination: the other fields are only in the
// proofs, so the compiler represents it by the machine integer alone.
type sized64⟨o⟩ = ∃x n, { int : x∈uint64 ; nat : n∈nat^o ; same : n ≡ to_nat x }

val sized : ∀x∈uint64, sized64⟨∞⟩ = fun x { { int = x, nat = to_nat x, same = {} } }

// Case analysis, as for a unary integer. This is also written
//   case d { 0u64 → z | p + 1u64 → s }
// where [p] is smaller than [d]. A recursive function on [d] has a type [∀o, sized64⟨o⟩ ⇒ …].
def case64⟨d:ι,z:τ,s:ι→τ⟩ =
  let x = d.int; let #erased n = d.nat; use d.same;
  if x =? 0u64 { z } else {
    use dec64 x {}; let y = x - 1u64; let l = to_nat y;
    case #erased n { Zero → ✂ | S[m] → let p = { int = y, nat = m, same = {} }; s⟨p⟩ }
  }

// The integer [x], smaller than the unary [n], for a recursion that does not go down one by one.
def smaller64⟨n:ι,x:ι⟩ = { int = x, nat = size n x {}, same = {} }

// Machine integers inside patterns, in a compiled loop.
include lib.nat
include lib.list
include lib.uint64
include lib.uint8
val weight : uint64 ⇒ uint64 = fun n { case n { 0u64 → 7u64 | 1u64 → 5u64 | 2u64 → 3u64 | 250u64 → 100u64 | m → m } }
val rec sum : list⟨uint64⟩ ⇒ uint64 ⇒ uint64 = fun l acc {
  case l { [] → acc | 0u64 :: 1u64 :: l → sum l (acc + 1000u64) | x :: l → sum l (acc + weight x) } }
val rec down : nat ⇒ uint64 ⇒ list⟨uint64⟩ = fun k n { case k { 0 → [] | S[k] → n :: down k ((n * 7u64 + 1u64) % 251u64) } }
val vowel : uint8 ⇒ nat = fun c { case c { 97u8 → 1 | 101u8 → 2 | 105u8 → 3 | 111u8 → 4 | 117u8 → 5 | _ → 0 } }
close sum down vowel
val main : {} = println_nat (to_nat (sum (down 60 0u64) 0u64 % 100u64)); println_nat (vowel 111u8); println_nat (vowel 98u8)

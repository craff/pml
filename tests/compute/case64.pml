// Case analysis on machine integers, with their size.
include lib.nat
include lib.uint64
include lib.uint64_rec

val rec count : ∀o, sized64⟨o⟩ ⇒ nat = fun d { case d { p + 1u64 → S[count p] | 0u64 → Zero } }
val rec half : ∀o, sized64⟨o⟩ ⇒ nat = fun d {
  case d {
    | 0u64 → Zero
    | p + 1u64 → case p { 0u64 → Zero | q + 1u64 → S[half q] }
  }
}
val _ : {} = println_nat (count (sized 5u64)); println_nat (half (sized 5u64))
val _ : {} = println_nat (case sized 2u64 { 0u64 → Zero | p + 1u64 → S[S[count p]] })

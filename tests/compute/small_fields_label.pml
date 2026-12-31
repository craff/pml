// The field [on] is read in the two types: the field [z] is in the header for one of them only.
include lib.bool
include lib.nat
include lib.list
include lib.uint64
include lib.uint8
type a = {on : bool; z : bool}
type b = {on : bool; z : nat}
val rec la : nat ⇒ list⟨a⟩ = fun k { case k { Zero → [] | S[p] → {on = true, z = (k ≤ₙ 3)} :: la p } }
val rec lb : nat ⇒ list⟨b⟩ = fun k { case k { Zero → [] | S[p] → {on = false, z = k} :: lb p } }
val rec ons : list⟨{on : bool; ⋯}⟩ ⇒ nat = fun l { case l { [] → 0 | r::l → if r.on { S[ons l] } else { ons l } } }
val rec za : list⟨a⟩ ⇒ nat = fun l { case l { [] → 0 | r::l → if r.z { S[za l] } else { za l } } }
val rec zb : list⟨b⟩ ⇒ nat = fun l { case l { [] → 0 | r::l → r.z +ₙ zb l } }
val _ : {} = let l = la (to_nat 4u64); println_nat (ons l); println_nat (za l)
val _ : {} = let l = lb (to_nat 4u64); println_nat (ons l); println_nat (zb l)
// The same with a number of 8 bits in the header.
type c = {on : bool; z : uint8}
val rec lc : nat ⇒ list⟨c⟩ = fun k { case k { Zero → [] | S[p] → {on = true, z = u8_of_u64 7u64} :: lc p } }
val rec zc : list⟨c⟩ ⇒ uint64 = fun l { case l { [] → 0u64 | r::l → u8_to_u64 r.z + zc l } }
val _ : {} = let l = lc (to_nat 2u64); println_nat (ons l); println_nat (to_nat (zc l))

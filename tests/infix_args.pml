include lib.nat
include lib.list

// Infix constructors in the arguments of types.
type corec hist⟨u:ι→ι→ο,l:ι⟩ = {} → ∃x:ι, { hd : u⟨l,x⟩ ; tl : hist⟨u,x::l⟩ }
type next⟨o,u:ι→ι→ο,l:ι⟩ = ∃x:ι, { hd : u⟨l,x⟩ ; tl : hist^o⟨u,x::l⟩ }

def same⟨a:ι,b:ι⟩ = a ≡ b
val cons_arg : ∀x l:ι, same⟨x::l,Cons[{hd = x, tl = l}]⟩ = qed
val cons_nil : ∀x:ι, same⟨x::[],x::[]⟩ = qed

// The sort of [l] is not given.
type corec grow⟨l⟩ = {} → grow⟨S[l]⟩
type corec both⟨l⟩ = {} → {a : both⟨0::l⟩; b : both⟨rev l⟩}

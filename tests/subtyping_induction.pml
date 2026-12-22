include lib.nat
include lib.list

// An induction hypothesis can not use what is known about the subject.
type rec empty = [ S of empty ]

val rec absurd : ∀a, empty ⇒ a = fun v { case v { S[p] → absurd p } }

val ¬ wrong : ∀x:ι, x∈(nat | x ≡ S[Zero]) ⇒ empty = fun x { x }
assert ¬ ∀x:ι, (x∈nat | x ≡ S[Zero]) ⊂ empty
assert ¬ ∀n:ι, (n∈nat | n ≡ S[S[Zero]]) ⊂ empty
assert ¬ nat ⊂ empty

// But it can be used when there is no induction.
assert ∀x:ι, (x∈nat | x ≡ S[Zero]) ⊂ [ S of nat ]
assert ∀x:ι, (x∈nat | x ≡ S[Zero]) ⊂ [ S of [ Zero ] ]

// Induction needing a condition on the subject.
type vec⟨a:ο,s:τ⟩ = ∃l:ι, l∈(list⟨a⟩ | length l ≡ s)

type rec slist⟨a,s:τ⟩ =
  [ Nil of ({} | s ≡ Zero)
  ; Cons of { hd : a; tl : ∃p:τ, slist⟨a,p⟩ | S[p] ≡ s}]

assert ∀s:τ,∀a:ο, vec⟨a,s⟩ ⊂ slist⟨a,s⟩
assert ∀a:ο, vec⟨a,S[0]⟩ ⊂ slist⟨a,S[0]⟩
assert ¬ ∀s:τ,∀a:ο, list⟨a⟩ ⊂ slist⟨a,s⟩
assert ¬ ∀s:τ,∀a:ο, vec⟨a,s⟩ ⊂ slist⟨a,S[s]⟩

type rec wrong_nil⟨a,s:τ⟩ =
  [ Nil of ({} | s ≡ S[0])
  ; Cons of { hd : a; tl : ∃p:τ, wrong_nil⟨a,p⟩ | S[p] ≡ s}]

type rec wrong_cons⟨a,s:τ⟩ =
  [ Nil of ({} | s ≡ Zero)
  ; Cons of { hd : a; tl : ∃p:τ, wrong_cons⟨a,p⟩ | p ≡ s}]

assert ¬ ∀s:τ,∀a:ο, vec⟨a,s⟩ ⊂ wrong_nil⟨a,s⟩
assert ¬ ∀s:τ,∀a:ο, vec⟨a,s⟩ ⊂ wrong_cons⟨a,s⟩

// Induction where the index of the type on the left changes.
assert ∀s:τ,∀a:ο, slist⟨a,s⟩ ⊂ list⟨a⟩

// Still not proved: this requires to find the witness for l.
assert ? ∀s:τ,∀a:ο, slist⟨a,s⟩ ⊂ vec⟨a,s⟩

// Induction where the condition on the subject is not preserved: it is about
// the root of the tree, and it must be forgotten.
include lib.bool
include lib.comparison

type rec bt⟨a⟩ = [ Nil ; Node of { l : bt⟨a⟩ ; e : a ; r : bt⟨a⟩ ; ⋯ } ]

val rec for_all : ∀a, (a ⇒ bool) ⇒ bt⟨a⟩ ⇒ bool = fun f t {
  case t {
    | []              → true
    | Node[{l, e, r}] → f e && for_all f l && for_all f r
  }
}

type rec st⟨a,c⟩ = [ Nil; Node of
  ∃e, { l : { t ∈ st⟨a,c⟩ | for_all (λx.is_Ls (c x e)) t }
      ; e : e ∈ a
      ; r : { t ∈ st⟨a,c⟩ | for_all (λx.is_Gr (c x e)) t }
      ; ⋯ } ]

assert ∀a,∀c, st⟨a,c⟩ ⊂ bt⟨a⟩
assert ∀a:ο,∀c,∀e:τ, (∃t:ι, t∈(st⟨a,c⟩ | for_all (λx.is_Ls (c x e)) t)) ⊂ bt⟨a⟩

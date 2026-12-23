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

// The conclusion of the induction hypothesis on the tail is needed.
assert ∀s:τ,∀a:ο, slist⟨a,s⟩ ⊂ vec⟨a,s⟩
assert ¬ ∀s:τ,∀a:ο, slist⟨a,s⟩ ⊂ vec⟨a,S[s]⟩
assert ¬ ∀s:τ,∀a:ο, list⟨a⟩ ⊂ vec⟨a,s⟩
assert ¬ ∀s:τ,∀a:ο, wrong_nil⟨a,s⟩ ⊂ vec⟨a,s⟩
assert ¬ ∀s:τ,∀a:ο, wrong_cons⟨a,s⟩ ⊂ vec⟨a,s⟩

// Only the condition about the length is preserved by the induction.
val is_nil : ∀a, list⟨a⟩ ⇒ bool = fun l { case l { [] → true | _::_ → false } }
assert ∀s:τ,∀a:ο, (∃l:ι, l∈((list⟨a⟩ | length l ≡ s) | is_nil l ≡ false))
                  ⊂ slist⟨a,s⟩
assert ∀s:τ,∀a:ο, (∃l:ι, l∈((list⟨a⟩ | is_nil l ≡ false) | length l ≡ s))
                  ⊂ slist⟨a,s⟩
assert ¬ ∀s:τ,∀a:ο, (∃l:ι, l∈(list⟨a⟩ | is_nil l ≡ false)) ⊂ slist⟨a,s⟩

// What is learned in one case or under an hypothesis stays there.
assert ∀s:τ, { f : (nat | s ≡ Zero) } ⊂ ({ f : nat } | s ≡ Zero)
assert ¬ ∀s:τ, { f : [ A of ({} | s ≡ Zero) ; B ] }
             ⊂ ({ f : [ A ; B ] } | s ≡ Zero)
assert ¬ ∀s:τ, { f : nat } ⊂ ({ f : s ≡ Zero ↪ nat } | s ≡ Zero)
assert ¬ ∀s:τ, { f : nat ⇒ (nat | s ≡ Zero) }
             ⊂ ({ f : nat ⇒ nat } | s ≡ Zero)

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

// Restrictions with unification variables: they must all be proved.
assert { f : nat } ⊂ (∃p:τ, ({ f : nat } | p ≡ Zero))
assert ¬ { f : nat } ⊂ (∃p:τ, ({ f : nat } | S[p] ≡ Zero))
assert ¬ { f : nat } ⊂ (∃p:τ, (({ f : nat } | p ≡ S[Zero]) | p ≡ Zero))
assert ¬ { f : nat } ⊂ (∃p:τ, (({ f : nat } | p ≡ Zero) | S[Zero] ≡ Zero))

// The size of a list that is built in the argument of a recursive call.
include lib.nat
include lib.option
include lib.list

type state = { l : list⟨nat⟩ ; n : nat }

val rec infix_arg : nat ⇒ state ⇒ nat = fun k w {
  case k { 0 → w.n | S[k] → infix_arg k { l = 1 :: w.l, n = w.n } } }

val rec cons_arg : nat ⇒ state ⇒ nat = fun k w {
  case k { 0 → w.n | S[k] → cons_arg k { l = Cons[{hd = 1, tl = w.l}], n = w.n } } }

// The first list decreases: [] has any size, so it can be smaller than [p.1].
val rec pop : ∀a, list⟨a⟩ × list⟨a⟩ ⇒ option⟨a⟩ = fun p {
  case p.2 { x::_ → Some[x] | [] → case p.1 { [] → None | _::_ → pop ([], rev p.1) } } }

// The size of [] is unknown when it is compared: it must be less than the one of [a].
val rec swap : list⟨nat⟩ ⇒ list⟨nat⟩ ⇒ nat = fun a b {
  case b { [] → case a { [] → 0 | _::_ → swap b [] } | _::_ → 0 } }

// Errors. A function that may fail has an argument [fail], which never gives a result, and receives the
// reason: usually the proof that the arguments are wrong.
include lib.bool

type neg⟨r⟩ = r → ∀x:ο, x

// The result of [f], or the one of [g] for the reason of the error. With [delim] around it, the program
// is total again: delim { catch (fun fail { … }) (fun reason { … }) } is written try fail { … } with reason { … }
val catch : ∀a r, (neg⟨r⟩ → a) ⇒ (r → a) → a = fun f g {
  save k { f (fun e { restore k (g e) }) } }

// The same for the functions that are not deterministic, for instance the ones on files.
type fails⟨r⟩ = r →ꜝ ∀x:ο, x
val catch_io : ∀a r, (fails⟨r⟩ →ꜝ a) ⇒ (r →ꜝ a) →ꜝ a = fun f g {
  save k { f (fun e { restore k (g e) }) } }

// ERROR: Arrow clash.
include lib.list
val rec many : ∀a, list⟨a⟩ ⇒ (a →ꜝ {}) ⇒ꜝ {} = fun l f { case l { [] → {} | n :: l → f n; many l f } }

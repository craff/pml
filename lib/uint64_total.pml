// The order of the machine integers, for the sorts.
include lib.bool
include lib.order
include lib.uint64
include lib.uint64_order

val leq_total64 : ∀x y∈uint64, x ≤ y || y ≤ x = fun x y { if x ≤ y { qed } else { use not_leq x y {}; qed } }
val by_value : total_preorder⟨uint64⟩ = { cmp = fun x y { x ≤ y }, refl = leq_refl64, trans = leq_trans64, total = leq_total64 }

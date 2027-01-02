include lib.bool
include lib.list

type rel⟨a⟩ = ∃cmp,
  { cmp   : cmp ∈ (a ⇒ a ⇒ bool); ⋯}

type preorder⟨a⟩ = ∃cmp,
  { cmp   : cmp ∈ (a ⇒ a ⇒ bool)
  ; refl  : ∀x∈a, cmp x x
  ; trans : ∀x y z∈a, cmp x y ⇒ cmp y z ⇒ cmp x z; ⋯ }

type order⟨a⟩ = ∃cmp,
  { cmp   : cmp ∈ (a ⇒ a ⇒ bool)
  ; refl  : ∀x∈a, cmp x x
  ; trans : ∀x y z∈a, cmp x y ⇒ cmp y z ⇒ cmp x z
  ; anti  : ∀x y∈a, cmp x y ⇒ cmp y x ⇒ x ≡ y; ⋯ }

type total_preorder⟨a⟩ = ∃cmp,
  { cmp   : cmp ∈ (a ⇒ a ⇒ bool)
  ; refl  : ∀x∈a, cmp x x
  ; trans : ∀x y z∈a, cmp x y ⇒ cmp y z ⇒ cmp x z
  ; total : ∀x y∈a, cmp x y || cmp y x; ⋯ }

type total_order⟨a⟩ = ∃cmp,
  { cmp   : cmp ∈ (a ⇒ a ⇒ bool)
  ; refl  : ∀x∈a, cmp x x
  ; trans : ∀x y z∈a, cmp x y ⇒ cmp y z ⇒ cmp x z
  ; anti  : ∀x y∈a, cmp x y ⇒ cmp y x ⇒ x ≡ y
  ; total : ∀x y∈a, cmp x y || cmp y x; ⋯ }

// The elements in the order of what [f] gives for them, and the opposite order.
val order_by : ∀a b, (a ⇒ b) ⇒ total_preorder⟨b⟩ ⇒ total_preorder⟨a⟩ = fun f o {
  { cmp = fun x y { o.cmp (f x) (f y) }, refl = fun x { o.refl (f x) }
  , trans = fun x y z h k { o.trans (f x) (f y) (f z) {} {} }, total = fun x y { o.total (f x) (f y) } } }
val opposite : ∀a, total_preorder⟨a⟩ ⇒ total_preorder⟨a⟩ = fun o {
  { cmp = fun x y { o.cmp y x }, refl = o.refl, trans = fun x y z h k { o.trans z y x {} {} }, total = fun x y { o.total y x } } }

// Order relation on natural numbers.

include lib.nat
include lib.nat_proofs

val nat_order : total_order⟨nat⟩ =
  { cmp = leq, refl = leq_refl, trans = leq_trans,
    total = leq_total, anti = leq_anti }

val nat_rev_order : total_order⟨nat⟩ =
  { cmp = geq, refl = geq_refl, trans = geq_trans,
    total = geq_total, anti = geq_anti }

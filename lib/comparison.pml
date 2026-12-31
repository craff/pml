type cmp = [Ls ; Eq ; Gr]
type cmp' = [Ls ; Eq ; Gr; Bot]

val is_Ls : cmp ⇒ bool =
  fun x { case x { Ls → true  | Eq → false | Gr → false } }
val is_Le : cmp ⇒ bool =
  fun x { case x { Ls → true  | Eq → true  | Gr → false } }
val is_Eq : cmp ⇒ bool =
  fun x { case x { Ls → false | Eq → true  | Gr → false } }
val is_Ge : cmp ⇒ bool =
  fun x { case x { Ls → false | Eq → true  | Gr → true  } }
val is_Gr : cmp ⇒ bool =
  fun x { case x { Ls → false | Eq → false | Gr → true  } }

val compose : cmp ⇒ cmp ⇒ cmp' = fun c1 c2 {
  case (c1, c2) {
    (Ls, Ls) → Ls
    (Ls, Eq) → Ls
    (Ls, Gr) → Bot
    (Eq, _)  → c2
    (Gr, Ls) → Bot
    (Gr, Eq) → Gr
    (Gr, Gr) → Gr
  }
}

val agree : cmp ⇒ cmp' ⇒ bool = fun c1 c2 {
  case (c1, c2) {
    (Ls, Ls)  → true
    (Ls, Eq)  → false
    (Ls, Gr)  → false
    (Ls, Bot) → true
    (Eq, Ls)  → false
    (Eq, Eq)  → true
    (Eq, Gr)  → false
    (Eq, Bot) → true
    (Gr, Ls)  → false
    (Gr, Eq)  → false
    (Gr, Gr)  → true
    (Gr, Bot) → true
  }
}

val inverse : cmp ⇒ cmp = fun c {
  case c {
    Ls → Gr
    Eq → Eq
    Gr → Ls
  }
}

type dcmp⟨a,b⟩ = [Ls ; Eq of a ≡ b ; Gr]

type rel⟨a⟩ = ∃f,
 { f     : f ∈ (a ⇒ a ⇒ cmp)
 ; sym   : ∀x y∈a, f y x ≡ inverse (f x y)
 ; ⋯}

type preorder⟨a⟩ = ∃f,
  { f     : f ∈ (a ⇒ a ⇒ cmp)
  ; sym   : ∀x y∈a, f y x ≡ inverse (f x y)
  ; refl  : ∀x∈a, f x x ≡ Eq
  ; trans : ∀x y z∈a, agree (f x z) (compose (f x y) (f y z))
  ; ⋯ }

type order⟨a⟩ = ∃f,
  { f     : f ∈ (a ⇒ a ⇒ cmp)
  ; sym   : ∀x y∈a, f y x ≡ inverse (f x y)
  ; refl  : ∀x∈a, f x x ≡ Eq
  ; trans : ∀x y z∈a, agree (f x z) (compose (f x y) (f y z))
  ; anti  : ∀x y∈a, f x y ≡ Eq ⇒ x ≡ y
  ; ⋯ }

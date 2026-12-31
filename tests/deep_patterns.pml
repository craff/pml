// Patterns inside patterns.
include lib.nat
include lib.nat_proofs
include lib.bool
include lib.list
include lib.option

val rec half : nat ⇒ nat = fun n {
  case n { 0 → 0 | S[0] → 0 | S[S[p]] → S[half p] }
}
val _ : half 7 ≡ 3 = qed

// The proofs follow the same cases.
val rec half_double : ∀n∈nat, half (n + n) ≡ n = fun n {
  case n { 0 → qed | S[p] → use half_double p; use add_n_succ p p; qed }
}

// Several values, and all the other cases.
val rec merge : list⟨nat⟩ ⇒ list⟨nat⟩ ⇒ list⟨nat⟩ = fun l m {
  case (l, m) {
    ([], _)            → m
    (_, [])            → l
    (x :: l', y :: m') → if x ≤ y { x :: merge l' m } else { y :: merge l m' }
  }
}
val _ : merge (1 :: 4 :: []) (2 :: 3 :: []) ≡ 1 :: 2 :: 3 :: 4 :: [] = qed

val rec pairs : ∀a, list⟨a⟩ ⇒ list⟨a × a⟩ = fun l {
  case l { x :: y :: l → (x, y) :: pairs l | _ → [] }
}

type point = { x : nat ; y : nat }
type shape = [ Circle of { center : point ; radius : nat } ; Segment of point × point ; Empty ]
val first_x : shape ⇒ nat = fun s {
  case s {
    Circle[{ center = { x }, radius = 0 }] → x
    Circle[c]                              → c.center.x
    Segment[({ x = 0 }, { x })]            → x
    Segment[({ x }, _)]                    → x
    Empty                                  → 0
  }
}
val _ : first_x Segment[({ x = 0, y = 1 }, { x = 5, y = 2 })] ≡ 5 = qed
val _ : first_x Circle[{ center = { x = 3, y = 1 }, radius = 2 }] ≡ 3 = qed

val both : option⟨option⟨bool⟩⟩ ⇒ bool = fun o {
  case o { Some[Some[b]] → b | _ → false }
}

// The variables of a pattern may have the names of the values.
val swap : nat ⇒ nat ⇒ nat = fun a b { case (a, b) { (S[b], a) → a + b | (_, b) → b } }
val _ : swap 5 7 ≡ 11 = qed

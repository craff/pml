// Patterns inside patterns, when the term of a line is copied in several branches.
include lib.nat
include lib.bool
include lib.list
include lib.option
include tests.compute.print

type rec tree = [ Leaf ; Red of { l : tree ; x : nat ; r : tree } ; Black of { l : tree ; x : nat ; r : tree } ]

val balance : tree ⇒ nat ⇒ tree ⇒ tree = fun a x b {
  case (a, b) {
    (Red[{ l = Red[{ l = a, x = x1, r = b }], x = x2, r = c }], d) → Red[{ l = Black[{ l = a, x = x1, r = b }], x = x2, r = Black[{ l = c, x = x, r = d }] }]
    (Red[{ l = a, x = x1, r = Red[{ l = b, x = x2, r = c }] }], d) → Red[{ l = Black[{ l = a, x = x1, r = b }], x = x2, r = Black[{ l = c, x = x, r = d }] }]
    (a, Red[{ l = Red[{ l = b, x = x2, r = c }], x = x3, r = d }]) → Red[{ l = Black[{ l = a, x = x, r = b }], x = x2, r = Black[{ l = c, x = x3, r = d }] }]
    (a, Red[{ l = b, x = x2, r = Red[{ l = c, x = x3, r = d }] }]) → Red[{ l = Black[{ l = a, x = x, r = b }], x = x2, r = Black[{ l = c, x = x3, r = d }] }]
    (_, _)                                                         → Black[{ l = a, x = x, r = b }]
  }
}
val rec insert : nat ⇒ tree ⇒ tree = fun x t {
  case t {
    Leaf                     → Red[{ l = Leaf, x = x, r = Leaf }]
    Red[{ l, x = y, r }]     → if x ≤ y { Red[{ l = insert x l, x = y, r = r }] } else { Red[{ l = l, x = y, r = insert x r }] }
    Black[{ l, x = y, r }]   → if x ≤ y { balance (insert x l) y r } else { balance l y (insert x r) }
  }
}
val black : tree ⇒ tree = fun t { case t { Red[c] → Black[c] | t → t } }
val rec depth : tree ⇒ nat = fun t {
  case t { Leaf → 0 | Red[c] → max (depth c.l) (depth c.r) | Black[c] → S[max (depth c.l) (depth c.r)] }
}
val rec print_tree : tree ⇒ {} = fun t {
  case t { Leaf → {} | Red[c] → print_tree c.l; print_nat c.x; print " "; print_tree c.r
                     | Black[c] → print_tree c.l; print_nat c.x; print " "; print_tree c.r }
}
val rec fill : nat ⇒ tree ⇒ tree = fun n t { case n { 0 → t | S[p] → fill p (black (insert n (black (insert (30 - n) t)))) } }
val main : {} = let t = fill 12 Leaf; print_tree t; print "\n"; println_nat (depth t)
val rec last : list⟨nat⟩ ⇒ nat = fun l { case l { [] → 9 | x :: [] → x | x :: y :: l → last (y :: l) } }
val _ : {} = println_nat (last (3 :: 5 :: 4 :: []))

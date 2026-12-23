// Folds on binary trees, with functions of different arities.
include lib.nat
include lib.list
include tests.compute.print

type rec tree⟨a⟩ = [ Leaf ; Node of { l : tree⟨a⟩ ; v : a ; r : tree⟨a⟩ } ]

val leaf : ∀a, tree⟨a⟩ = Leaf
val node : ∀a, tree⟨a⟩ ⇒ a ⇒ tree⟨a⟩ ⇒ tree⟨a⟩ = fun l v r {
  Node[{ l = l, v = v, r = r }]
}

val rec fold : ∀a b, (b ⇒ a ⇒ b ⇒ b) ⇒ b ⇒ tree⟨a⟩ ⇒ b = fun f e t {
  case t { Leaf → e | Node[n] → f (fold f e n.l) n.v (fold f e n.r) }
}
val rec foldl : ∀a b, (b ⇒ a ⇒ b) ⇒ b ⇒ tree⟨a⟩ ⇒ b = fun f e t {
  case t { Leaf → e | Node[n] → foldl f (f (foldl f e n.l) n.v) n.r }
}
val rec foldr : ∀a b, (a ⇒ b ⇒ b) ⇒ tree⟨a⟩ ⇒ b ⇒ b = fun f t e {
  case t { Leaf → e | Node[n] → foldr f n.l (f n.v (foldr f n.r e)) }
}

val t : tree⟨nat⟩ = node (node leaf 1 leaf) 2 (node leaf 3 leaf)
val empty : list⟨nat⟩ = []

// 3 arguments, then 4: elements from left to right with an accumulator.
val t1 : {} = println_nat (fold (fun x v y { x + v + y }) 0 t)
val to_list : tree⟨nat⟩ ⇒ list⟨nat⟩ ⇒ list⟨nat⟩ =
  fold (fun f v g acc { f (v :: g acc) }) (fun acc { acc })
val t2 : {} = print_l (to_list t [])
// The result is a tree.
val mirror : tree⟨nat⟩ ⇒ tree⟨nat⟩ = fold (fun x v y { node y v x }) leaf
val t3 : {} = print_l (to_list (mirror t) [])

// 2 arguments, then 3 and 4.
val t4 : {} = println_nat (foldl (fun acc v { acc * 2 + v }) 0 t)
val k1 : nat ⇒ nat = foldl (fun k v x { k (v * x) }) succ t
val t5 : {} = println_nat (k1 2)
val k2 : nat ⇒ nat ⇒ nat = foldl (fun k v x y { k y (v + x) }) mul t
val t6 : {} = println_nat (k2 1 2)

val t7 : {} = print_l (foldr (fun v acc { v :: acc }) t empty)
val k3 : nat ⇒ nat = foldr (fun v k x { k (x + v) }) t (fun x { x * 2 })
val t8 : {} = println_nat (k3 1)

// A tree of functions.
val tf : tree⟨nat ⇒ nat⟩ = node (node leaf succ leaf) (mul 3) (node leaf (fun x { x + 4 }) leaf)
val t9 : {} = println_nat (foldl (fun acc f { f acc }) 1 tf)
val t10 : {} = println_nat (foldr (fun f acc { f acc }) tf 1)

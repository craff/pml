// The same fold functions are used with functions of different arities: when the
// result of the fold is a function, the function given to the fold may take
// more arguments than fold gives.
include lib.nat
include lib.list
include tests.compute.print

val l : list⟨nat⟩ = 1 :: 2 :: 3 :: []
val empty : list⟨nat⟩ = []

// fold_left, functions with 2, 3 and 4 arguments.
val t1 : {} = println_nat (fold_left (fun acc x { acc * 2 + x }) 0 l)
val l2 : nat ⇒ nat = fold_left (fun k x y { k (x + y) }) (fun y { y }) l
val t2 : {} = println_nat (l2 10)
val l3 : nat ⇒ nat ⇒ nat =
  fold_left (fun k x y z { k z (x + y) }) (fun y z { y * 10 + z }) l
val t3 : {} = println_nat (l3 0 1)
// 2 arguments, but the result is a function.
val l4 : nat ⇒ nat = fold_left (fun k x { fun y { k (x * y) } }) succ l
val t4 : {} = println_nat (l4 2)
// A function already defined or partially applied.
val t5 : {} = println_nat (fold_left add 0 l)
val add3 : nat ⇒ nat ⇒ nat ⇒ nat = fun x y z { x + y + z }
val t6 : {} = println_nat (fold_left (add3 1) 0 l)

// fold_right.
val t7 : {} = println_nat (fold_right (fun x acc { acc * 2 + x }) l 0)
val t8 : {} = print_l (fold_right (fun x acc { x :: acc }) l empty)
// fold_left written with fold_right, with a function with 3 arguments.
val fl : ∀a b, (a ⇒ b ⇒ a) ⇒ a ⇒ list⟨b⟩ ⇒ a = fun f a l {
  fold_right (fun x k acc { k (f acc x) }) l (fun x { x }) a
}
val t9 : {} = println_nat (fl (fun acc x { acc * 2 + x }) 0 l)
val fs : nat ⇒ nat = fl (fun k x y { k (x + y) }) (fun y { y * 2 }) l
val t10 : {} = println_nat (fs 1)

// Lists of functions with different arities.
val gs : list⟨nat ⇒ nat ⇒ nat⟩ =
  add :: (fun x { mul (x + 1) }) :: (fun x y { y }) :: add3 5 :: []
val t11 : {} = println_nat (fold_left (fun acc g { g acc 2 }) 1 gs)
val t12 : {} = println_nat (fold_right (fun g acc { g 1 acc }) gs 0)

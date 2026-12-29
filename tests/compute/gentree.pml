include lib.nat
include tests.gentree

val rec sum_b : btree⟨nat⟩ ⇒ nat = fun t {
  case t { [] → 0 | x::c → x + sum_b c.1 + sum_b c.2 }
}
val leaf : nat ⇒ btree⟨nat⟩ = fun x { x :: ([], []) }
val b : btree⟨nat⟩ = 1 :: (leaf 2, 3 :: (leaf 4, []))
val t1 : {} = println_nat (sum_b (bmap (fun x { x + 1 }) b))

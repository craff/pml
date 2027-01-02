// Arrays that contain integers of all sizes, small constructors, and other values.
include lib.bool
include lib.nat
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.array

val rec print_digits : nat ⇒ uint64 ⇒ {} = fun k n {
  case k {
    Zero → {}
    S[k] → if n =? 0u64 { {} } else {
      print_digits k (n / 2u64);
      if n % 2u64 =? 0u64 { print "0" } else { print "1" } }
  }
}
val show_u64 : uint64 ⇒ {} = fun n { print "b"; print_digits 64 n; print " " }
val show_nat : nat ⇒ {} = fun n { print_nat n; print " " }
val show_bool : bool ⇒ {} = fun b { if b { print "t" } else { print "f" } }

val rec iter_from : ∀a, nat ⇒ (a ⇒ {}) ⇒ array⟨uint64,a⟩ ⇒ uint64 ⇒ {} = fun k f t i {
  case k {
    Zero → {}
    S[k] → if inside t i { f (array_get t i); iter_from k f t (i + 1u64) } else { {} }
  }
}
val iter : ∀a, (a ⇒ {}) ⇒ array⟨uint64,a⟩ ⇒ {} =
  fun f t { iter_from 50 f t (array_min t); print "\n" }

// The primitives of the library are used for all the types.
val nats : array⟨uint64,nat⟩ = [| 3, 1, 4, 1, 5 |]
val ints : array⟨uint64,uint64⟩ = array_init 2u64 9u64 (fun i { i * i })
val bools : array⟨uint64,bool⟩ = array_map (fun x { x < 30u64 }) ints
val _ : {} = iter show_nat nats
val _ : {} = iter show_u64 ints
val _ : {} = iter show_bool bools
val _ : {} = iter show_nat (array_map (fun x { S[x] }) nats)
val _ : {} = iter show_nat (array_map (fun x { if x < 30u64 { 1 } else { 2 } }) ints)
val _ : {} = iter show_u64 (array_map (fun x { if x { 1u64 } else { 2u64 } }) bools)
val _ : {} = iter show_u64 (array_make 3u64 7u64 11u64)
val _ : {} = iter show_nat (array_make 3u64 7u64 6)
val _ : {} = iter show_nat (array_make 3u64 2u64 6)
val _ : {} = iter show_u64 (array_init 3u64 2u64 (fun i { i }))
val _ : {} = show_u64 (array_min (array_make 3u64 2u64 6));
             show_u64 (array_max (array_make 3u64 2u64 6)); print "\n"

val put : ∀a, array⟨uint64,a⟩ ⇒ uint64 ⇒ a ⇒ array⟨uint64,a⟩ = fun t i x {
  if inside t i { array_set t i x } else { t } }
val _ : {} = iter show_nat (put (put nats 1u64 8) 7u64 9); iter show_nat nats
val _ : {} = iter show_u64 (put (put ints 1u64 8u64) 7u64 9u64); iter show_u64 ints
val _ : {} = iter show_bool (put bools 2u64 false); iter show_bool bools

// Arrays of arrays, of lists, of closures.
val mat : array⟨uint64,array⟨uint64,uint64⟩⟩ =
  array_init 1u64 4u64 (fun i { array_init i 4u64 (fun j { i * j }) })
val _ : {} = iter (iter show_u64) mat
val _ : {} = iter (iter show_u64) (array_map (array_map (fun x { x + 1u64 })) mat)
val rec repeat : ∀a, nat ⇒ a ⇒ list⟨a⟩ =
  fun n x { case n { Zero → [] | S[n] → x :: repeat n x } }
val rec len : ∀a, list⟨a⟩ ⇒ nat = fun l { case l { [] → 0 | _::l → S[len l] } }
val _ : {} = iter show_nat (array_map len (array_map (fun n { repeat n n }) nats))
val adds : array⟨uint64,nat ⇒ nat⟩ = array_map (fun n { fun m { n +ₙ m } }) nats
val _ : {} = iter show_nat (array_map (fun f { f 2 }) adds)

// A type with arrays inside.
type rec tree⟨a⟩ = [Leaf of a ; Node of array⟨uint64,tree⟨a⟩⟩]
val rec incr : tree⟨nat⟩ ⇒ tree⟨nat⟩ = fun t {
  case t { Leaf[x] → Leaf[S[x]] | Node[t] → Node[array_map incr t] }
}
val rec show_tree : tree⟨nat⟩ ⇒ {} = fun t {
  case t { Leaf[x] → show_nat x
         | Node[t] → let _ = array_map show_tree t; print "\n" }
}
val leaf : nat ⇒ tree⟨nat⟩ = fun n { Leaf[n] }
val _ : {} = show_tree (incr (Node[[| leaf 1, Node[array_map leaf nats], leaf 2 |]]))

// Many arrays.
val put_nat : array⟨uint64,nat⟩ ⇒ uint64 ⇒ nat ⇒ array⟨uint64,nat⟩ = fun t i x { put t i x }
val rec many : nat ⇒ array⟨uint64,nat⟩ ⇒ array⟨uint64,uint64⟩ ⇒ {} = fun k t u {
  case k { Zero → iter show_nat t; iter show_u64 u
         | S[k] → many k (put_nat t 2u64 k) (array_map (fun x { x * 3u64 }) u) }
}
val _ : {} = many 200 nats ints

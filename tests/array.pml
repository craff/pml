// Arrays: computations and laws in the proofs, and what must be refused.
include lib.bool
include lib.nat
include lib.uint64
include lib.uint64_proofs
include lib.array
include lib.int32

val t : array⟨nat⟩ = [| 3, 1, 4 |]
val e : array⟨nat⟩ = [||]
val g1 : array_get t 1u64 ≡ 1 = qed
val g2 : array_get (array_set t 1u64 7) 1u64 ≡ 7 = qed
val g3 : array_max t ≡ 2u64 = qed
val g4 : inside e 0u64 ≡ false = qed
val sq : array⟨uint64⟩ = array_init 2u64 9u64 (fun i { i * i })
val g5 : array_get sq 5u64 ≡ 25u64 = qed
val m : array⟨bool⟩ = array_map (fun x { x < 30u64 }) sq
val g6 : array_get m 5u64 ≡ true = qed
val g7 : array_get m 6u64 ≡ false = qed

val ¬ bad1 : nat = array_get t 3u64
val ¬ bad2 : array⟨nat⟩ = [| 3, true |]
val ¬ bad3 : array⟨nat⟩ ⇒ nat = fun t { array_get t 0u64 }
val ¬ bad4 : t ≡ array_set t 0u64 5 = qed
val ¬ bad5 : array⟨uint64⟩ = array_make 0u64 5u64 true

// The first index may be negative.
type array32⟨a⟩ = primitive⟨int32_array, a⟩
val get32 : ∀a, ∀t∈array32⟨a⟩, (∃i, i∈(int32 | primitive int32_array_in t i)) ⇒ a =
  primitive int32_array_get
val s : array32⟨bool⟩ = [| -1i32 : true, false, true |]
val g8 : get32 s -1i32 ≡ true = qed
val g9 : get32 s 0i32 ≡ false = qed
val ¬ bad6 : bool = get32 s 2i32
val ¬ bad7 : array⟨bool⟩ = s

// The functions of [init] and [map] cannot give their continuation.
val ¬ bad8 : array⟨nat⟩ → array⟨nat⟩ =
  fun t { array_map (fun x { save k { restore k x } }) t }

// A type with subtyping, and a recursive type.
val sub : array⟨[true]⟩ ⇒ array⟨bool⟩ = fun t { t }
val ¬ bad9 : array⟨bool⟩ ⇒ array⟨[true]⟩ = fun t { t }
type rec tree⟨a⟩ = [Leaf of a ; Node of array⟨tree⟨a⟩⟩]
val rec mirror : ∀a, tree⟨a⟩ ⇒ tree⟨a⟩ = fun t {
  case t { Leaf[x] → Leaf[x] | Node[t] → Node[array_map mirror t] }
}

// Some proofs with the laws.
val swap : ∀a, ∀t∈array⟨a⟩, index⟨t⟩ ⇒ index⟨t⟩ ⇒ array⟨a⟩ = fun t i j {
  let x = array_get t i; let y = array_get t j;
  let u = array_set t i y;
  use inside_set t i y j;
  array_set u j x
}
val map_map : ∀a b c, ∀f∈(a ⇒ b), ∀g∈(b ⇒ c), ∀t∈array⟨a⟩, ∀i∈index⟨t⟩,
    array_get (array_map g (array_map f t)) i ≡ g (f (array_get t i)) = fun f g t i {
  let u = array_map f t;
  use inside_map f t i; use get_map f t i; use get_map g u i; qed
}

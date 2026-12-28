// Several threads build and read arrays.
include lib.bool
include lib.nat
include lib.uint64
include lib.array

type rec tree⟨a⟩ = [Leaf of array⟨uint64,a⟩ ; Node of array⟨uint64,tree⟨a⟩⟩]

val rec build : ∀a, (uint64 ⇒ a) ⇒ nat ⇒ uint64 ⇒ tree⟨a⟩ = fun f n x {
  case n {
    Zero → Leaf[array_init 0u64 9u64 (fun i { f (x + i) })]
    S[n] → let t = array_init 1u64 4u64 (fun i { parallel { build f n (x * 4u64 + i) } });
           Node[array_map (fun l { force l }) t]
  }
}
val rec map : ∀a b, (a ⇒ b) ⇒ nat ⇒ tree⟨a⟩ ⇒ tree⟨b⟩ = fun f k t {
  case t {
    Leaf[t] → Leaf[array_map f t]
    Node[t] → let t = array_map (fun u { parallel { map f k u } }) t;
              Node[array_map (fun l { force l }) t]
  }
}
val rec fold_from : ∀a b, nat ⇒ (a ⇒ b ⇒ b) ⇒ array⟨uint64,a⟩ ⇒ uint64 ⇒ b ⇒ b = fun n f t i acc {
  case n { Zero → acc
         | S[n] → if inside t i { fold_from n f t (i + 1u64) (f (array_get t i) acc) }
                  else { acc } }
}
val rec fold : ∀a b, (a ⇒ b ⇒ b) ⇒ tree⟨a⟩ ⇒ b ⇒ b = fun f t acc {
  case t {
    Leaf[t] → fold_from 10 f t 0u64 acc
    Node[t] → fold_from 4 (fold f) t 1u64 acc
  }
}
val rec print_digits : nat ⇒ uint64 ⇒ {} = fun k n {
  case k {
    Zero → {}
    S[k] → if n =? 0u64 { {} } else {
      print_digits k (n / 2u64);
      if n % 2u64 =? 0u64 { print "0" } else { print "1" } }
  }
}
val hash : uint64 ⇒ uint64 ⇒ uint64 = fun x acc { acc * 31u64 + x }
val hash_nat : nat ⇒ uint64 ⇒ uint64 =
  fun n acc { case n { Zero → acc * 5u64 | S[_] → acc * 7u64 + 1u64 } }
val hash_bool : bool ⇒ uint64 ⇒ uint64 =
  fun b acc { if b { acc * 3u64 } else { acc + 1u64 } }
val pred : nat ⇒ nat = fun n { case n { Zero → 3 | S[p] → p } }
val to_nat : uint64 ⇒ nat = fun x { if x % 3u64 =? 0u64 { 0 } else { 1 } }
close build map fold hash hash_nat hash_bool print_digits
val t1 : tree⟨uint64⟩ = build (fun x { x * 2u64 }) 4 1u64
val _ : {} = print_digits 64 (fold hash (map (fun x { x + 1u64 }) 0 t1) 0u64); print "\n"
val t2 : tree⟨nat⟩ = build to_nat 4 2u64
val _ : {} = print_digits 64 (fold hash_nat (map pred 0 t2) 1u64); print "\n"
val t3 : tree⟨bool⟩ = map (fun x { x % 3u64 =? 0u64 }) 0 t1
val _ : {} = print_digits 64 (fold hash_bool t3 1u64); print "\n"

// Updates of the arrays of each thread.
val upd : ∀t∈array⟨uint64,nat⟩, index⟨uint64,t⟩ ⇒ nat ⇒ array⟨uint64,nat⟩ =
  fun t i x { array_update t i S[x] }
val rec fill : nat ⇒ array⟨uint64,nat⟩ ⇒ uint64 ⇒ nat ⇒ array⟨uint64,nat⟩ = fun k t i x {
  case k { Zero → t
         | S[k] → let j = i % 5u64;
                  fill k (if inside t j { upd t j x } else { t }) (i + 1u64) x }
}
val rec all : nat ⇒ uint64 ⇒ uint64 = fun k acc {
  case k {
    Zero → acc
    S[k] → let a = parallel { fill 20 (array_make 0u64 4u64 0) 1u64 k };
           let t = all k (acc * 3u64 + 1u64);
           fold_from 5 hash_nat (force a) 0u64 t }
}
close all
val _ : {} = print_digits 64 (all 40 1u64); print "\n"

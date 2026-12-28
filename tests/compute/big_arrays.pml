// Arrays that are too big for the minor heaps, with integers and with blocks.
include lib.bool
include lib.nat
include lib.uint64
include lib.array
include tests.compute.print

type pair = { x : uint64; y : uint64 }
val put : ∀a, array⟨uint64,a⟩ ⇒ uint64 ⇒ a ⇒ array⟨uint64,a⟩ = fun t i x {
  if inside t i { array_update t i x } else { t } }
val copy_put : ∀a, array⟨uint64,a⟩ ⇒ uint64 ⇒ a ⇒ array⟨uint64,a⟩ = fun t i x {
  if inside t i { array_set t i x } else { t } }

val steps : nat = 1000
val rec total : ∀a, nat ⇒ nat ⇒ (a ⇒ uint64) ⇒ array⟨uint64,a⟩ ⇒ uint64 ⇒ uint64 ⇒ uint64 =
  fun n m f t i acc {
    case m {
      Zero → case n { Zero → acc | S[n] → total n steps f t i acc }
      S[m] → if inside t i { total n m f t (i + 1u64) ((acc * 31u64 + f (array_get t i)) % 99991u64) }
             else { acc }
    }
  }
val sum : pair ⇒ uint64 = fun p { p.x + p.y }
val show_hash : uint64 ⇒ {} = fun n { print_nat (to_nat (n % 97u64)); print "\n" }
val show_numbers : array⟨uint64,uint64⟩ ⇒ {} = fun t { show_hash (total 20 0 (fun x { x }) t 0u64 0u64) }
val show_pairs : array⟨uint64,pair⟩ ⇒ {} = fun t { show_hash (total 20 0 sum t 0u64 0u64) }

val double : uint64 ⇒ pair = fun i { { x = i, y = i * 3u64 } }
val rec change : nat ⇒ array⟨uint64,pair⟩ ⇒ uint64 ⇒ array⟨uint64,pair⟩ = fun n t i {
  case n {
    Zero → t
    S[n] → change n (put t (i * 7u64) { x = i, y = 0u64 }) (i + 1u64)
  }
}

val test : uint64 ⇒ {} = fun size {
  let t = array_init 0u64 size (fun i { i * i });
  show_numbers t;
  show_numbers (copy_put t 5u64 1u64); show_numbers t;
  let u = array_map double t;
  show_pairs u;
  show_pairs (change 500 u 1u64);
  let v = array_make 0u64 size (double size);
  show_pairs (copy_put v 9u64 (double 4u64)); show_pairs v;
  let w = array_init 0u64 size (fun i { parallel { double i } });
  show_pairs (array_map (fun x { force x }) w)
}
val rec loop : nat ⇒ uint64 ⇒ {} = fun n size {
  case n { Zero → {} | S[n] → test size; loop n (size * 2u64) } }
close total test loop
val _ : {} = loop 4 1500u64

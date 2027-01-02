// Arrays that change in place.
include lib.bool
include lib.nat
include lib.uint64
include lib.array
include tests.compute.print

val rec iter_from : ∀a, nat ⇒ (a ⇒ {}) ⇒ array⟨uint64,a⟩ ⇒ uint64 ⇒ {} = fun k f t i {
  case k {
    Zero → print "\n"
    S[k] → if inside t i { f (array_get t i); iter_from k f t (i + 1u64) } else { print "\n" }
  }
}
val iter : ∀a, (a ⇒ {}) ⇒ array⟨uint64,a⟩ ⇒ {} = fun f t { iter_from 20 f t (array_min t) }
val put : ∀a, array⟨uint64,a⟩ ⇒ uint64 ⇒ a ⇒ array⟨uint64,a⟩ = fun t i x {
  if inside t i { array_update t i x } else { t } }
val show_nat : nat ⇒ {} = fun n { print_nat n; print " " }
val show_u64 : uint64 ⇒ {} = fun n { show_nat (to_nat n) }
val show_bool : bool ⇒ {} = fun b { if b { print "t" } else { print "f" } }

// The same loop for several types.
val rec fill : ∀a, nat ⇒ (uint64 ⇒ a) ⇒ array⟨uint64,a⟩ ⇒ uint64 ⇒ array⟨uint64,a⟩ =
  fun k f t i { case k { Zero → t | S[k] → fill k f (put t i (f i)) (i + 1u64) } }
val _ : {} = iter show_u64 (fill 5 (fun i { i % 7u64 }) (array_make 1u64 9u64 0u64) 2u64)
val _ : {} = iter show_nat (fill 5 to_nat (array_make 1u64 9u64 6) 2u64)
val _ : {} = iter show_bool (fill 5 (fun i { i % 2u64 =? 0u64 }) (array_make 1u64 9u64 true) 2u64)

// An exchange, and an array in a record that is also updated.
val swap : ∀a, array⟨uint64,a⟩ ⇒ uint64 ⇒ uint64 ⇒ array⟨uint64,a⟩ = fun t i j {
  if inside t i { if inside t j {
    let x = array_get t i; let y = array_get t j; put (put t i y) j x
  } else { t } } else { t }
}
type state⟨a⟩ = {t : array⟨uint64,a⟩; n : uint64}
val rec rotate : ∀a, nat ⇒ state⟨a⟩ ⇒ state⟨a⟩ = fun k s {
  case k {
    Zero → s
    S[k] → let n = s.n; let t = swap s.t n (n + 1u64); rotate k {t = t, n = n + 1u64}
  }
}
val _ : {} =
  let s = rotate 4 {t = array_init 0u64 6u64 (fun i { i * 2u64 }), n = 1u64};
  iter show_u64 s.t; show_u64 s.n; print "\n"

// A copy, when the old array is still used.
val copy : ∀a, array⟨uint64,a⟩ ⇒ array⟨uint64,a⟩ = fun t { array_map (fun x { x }) t }
val _ : {} =
  let t = array_init 0u64 3u64 (fun i { i });
  let u = swap (copy t) 0u64 3u64;
  iter show_u64 t; iter show_u64 u

// New values in an old array.
val put_nat : array⟨uint64,nat⟩ ⇒ uint64 ⇒ array⟨uint64,nat⟩ = fun t i {
  put t (i % 5u64) S[to_nat (i % 4u64)] }
val rec cycle : nat ⇒ array⟨uint64,nat⟩ ⇒ uint64 ⇒ array⟨uint64,nat⟩ = fun k t i {
  case k { Zero → t | S[p] → cycle p (put_nat t i) (i + 1u64) } }
val _ : {} = iter show_nat (cycle 300 (array_make 0u64 4u64 0) 0u64)

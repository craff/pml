// Parts of arrays, for several types of elements, which are updated in place.
include lib.bool
include lib.nat
include lib.uint64
include lib.list
include lib.array
include lib.array_split
include tests.compute.print

val rec show_from : ∀a, nat ⇒ (a ⇒ nat) ⇒ array⟨uint64,a⟩ ⇒ uint64 ⇒ {} = fun n f t i {
  case n {
    Zero → print "\n"
    S[n] → if inside t i { print_nat (f (array_get t i)); print " " } else { print "- " };
           show_from n f t (i + 1u64)
  }
}
val show_all : ∀a, (a ⇒ nat) ⇒ array⟨uint64,a⟩ ⇒ {} = fun f t { show_from 9 f t 0u64 }
val bounds : ∀a, array⟨uint64,a⟩ ⇒ {} = fun t {
  print_nat (to_nat (array_min t)); print " "; print_nat (to_nat (array_max t)); print "\n" }
val put : ∀a, array⟨uint64,a⟩ ⇒ uint64 ⇒ a ⇒ array⟨uint64,a⟩ = fun t i x {
  if inside t i { array_update t i x } else { t } }
// A copy of the part, because the old one is still used.
val change : ∀a, array⟨uint64,a⟩ ⇒ uint64 ⇒ a ⇒ array⟨uint64,a⟩ = fun t i x {
  if inside t i { array_set t i x } else { [||] } }

// Cut in 2^n pieces, change the first element of each of them, and join them.
val rec pieces : ∀a, (a ⇒ a) ⇒ nat ⇒ array⟨uint64,a⟩ ⇒ uint64 ⇒ uint64 ⇒ array⟨uint64,a⟩ =
  fun f n t i j {
    case n {
      Zero → if inside t i { array_update t i (f (array_get t i)) } else { t }
      S[n] →
        let m = i + (j - i) / 2u64;
        let p = array_left t m; let q = array_right t m;
        let l = pieces f n p i m;
        let r = pieces f n q m j;
        array_join l r
    }
  }

val test : ∀a, (a ⇒ a) ⇒ (a ⇒ nat) ⇒ array⟨uint64,a⟩ ⇒ a ⇒ {} = fun f to t x {
  show_all to t;
  let p = array_left t 4u64; let q = array_right t 4u64;
  bounds p; bounds q;
  bounds (array_left t 0u64); bounds (array_right t 20u64);
  let c = change p 2u64 x;
  show_all to p; show_all to c; show_all to q;
  show_all to (array_join q c);
  let l = put p 3u64 x;
  let r = put q 7u64 x;
  let u = put (array_join l r) 5u64 x;
  show_all to (array_map f (array_right u 5u64));
  show_all to u;
  show_all to (pieces f 2 u 1u64 9u64);
  print "\n"
}
close pieces show_from

type point = {x : uint64; y : nat}
val diagonal : uint64 ⇒ point = fun i { {x = i, y = to_nat i} }
val sum : point ⇒ nat = fun p { to_nat p.x +ₙ p.y }

val _ : {} = test (fun i { i + 1u64 }) to_nat (array_init 1u64 8u64 (fun i { 2u64 * i })) 0u64
val _ : {} = test (fun n { S[n] }) (fun n { n }) (array_init 1u64 8u64 to_nat) 0
val _ : {} = test not (fun b { if b { 1 } else { 0 } })
               (array_init 1u64 8u64 (fun i { i % 3u64 =? 0u64 })) true
val _ : {} = test (fun p { diagonal (p.x + 1u64) }) sum (array_init 1u64 8u64 diagonal) (diagonal 0u64)

// Elements with several representations.
type mixed = [ A ; N of uint64 ; P of point ]
val next_mixed : mixed ⇒ mixed = fun x {
  case x { A → N[1u64] | N[i] → P[diagonal i] | P[_] → A } }
val code : mixed ⇒ nat = fun x {
  case x { A → 0 | N[i] → to_nat i | P[p] → 10 +ₙ p.y } }
val new_mixed : uint64 ⇒ mixed = fun i {
  if i % 3u64 =? 0u64 { A } else { if i % 3u64 =? 1u64 { N[i] } else { P[diagonal i] } } }
val none : mixed = A
val _ : {} = test next_mixed code (array_init 1u64 8u64 new_mixed) none

// Arrays built in other ways: they have the same representation as the parts.
val _ : {} = show_all to_nat (array_join [| 1u64, 2u64 |] [| 3u64, 4u64, 5u64 |])
val sevens : {} ⇒ array⟨uint64,uint64⟩ = fun _ { array_make 2u64 4u64 7u64 }
val _ : {} =
  let t = array_join (sevens {}) (array_right [| 1u64, 2u64, 3u64 |] 1u64);
  show_all to_nat t; bounds t; show_all to_nat (change t 6u64 9u64)
val _ : {} = bounds (array_join (array_left [| 1u64 |] 0u64) (sevens {}))

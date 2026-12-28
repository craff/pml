// Parts of arrays, for several types of elements, which are updated in place.
include lib.bool
include lib.nat
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.list
include lib.array
include lib.array_part
include tests.compute.print

val rec show_from : ∀a, nat ⇒ (a ⇒ nat) ⇒ array⟨uint64,a⟩ ⇒ uint64 ⇒ {} = fun n f t i {
  case n {
    Zero → print "\n"
    S[n] → if inside t i { print_nat (f (array_get t i)); print " " } else { print "- " };
           show_from n f t (i + 1u64)
  }
}
val show_all : ∀a, (a ⇒ nat) ⇒ array⟨uint64,a⟩ ⇒ {} = fun f t { show_from 30 f t 0u64 }

// Change the elements from [k].
val rec change : ∀a, (a ⇒ a) ⇒ nat ⇒ ∀lo hi∈uint64, between_part⟨a,lo,hi⟩ ⇒ uint64 ⇒
    between_part⟨a,lo,hi⟩ =
  fun f n lo hi t k {
    case n {
      Zero → t
      S[n] →
        if lo ≤ k && k ≤ hi {
          use inside_bounds lo hi t k {} {};
          let x = f (part_get t k); use min_part t k x; use max_part t k x;
          change f n lo hi (part_update t k x) (k + 1u64)
        } else { t }
    }
  }

// Cut in 2^n pieces, change some elements of each of them, and join them.
val rec pieces : ∀a, (a ⇒ a) ⇒ nat ⇒ ∀lo hi∈uint64, between_part⟨a,lo,hi⟩ ⇒
    between_part⟨a,lo,hi⟩ =
  fun f n lo hi t {
    let a such that t : part⟨a⟩;
    case n {
      Zero → change f 3 lo hi t lo
      S[n] →
        let d = (hi - lo) / 16u64 * 8u64; let m = lo + d;
        if (lo < m && m ≤ hi) && (m - lo) % 8u64 =? 0u64 {
          use lt_leq lo m {};
          let e : aligned⟨a,m - array_min t⟩ = Any[{}];
          use bounds_left t lo hi {} m {} e; use bounds_right t lo hi {} m {} e;
          let l = part_left t m e; let r = part_right t m e;
          let l = pieces f n lo (m - 1u64) l;
          let r = pieces f n m hi r;
          use bounds_join l r lo m hi {} {} {} {};
          part_join l r lo m hi {} {} {}
        } else { change f 3 lo hi t lo }
    }
  }

val test : ∀a, (a ⇒ a) ⇒ (a ⇒ nat) ⇒ uint64 ⇒ ∀hi∈uint64, (uint64 ⇒ a) ⇒ {} =
  fun f to lo hi g {
    if lo ≤ hi {
      let t = array_init lo hi g;
      use min_init lo hi g {}; use max_init lo hi g {};
      show_all to t;
      let u = pieces f 3 lo hi t;
      let v = part_array u lo hi {};
      show_all to v;
      show_all to (array_map f v)
    } else { {} }
  }
close pieces show_from change

type point = {x : uint64; y : nat}
val diagonal : uint64 ⇒ point = fun i { {x = i % 4u64, y = to_nat (i % 3u64)} }
val sum : point ⇒ nat = fun p { to_nat p.x +ₙ p.y }
type mixed = [ A ; N of uint64 ; P of point ]
val next_mixed : mixed ⇒ mixed = fun x {
  case x { A → N[1u64] | N[i] → P[diagonal i] | P[_] → A } }
val code : mixed ⇒ nat = fun x {
  case x { A → 0 | N[i] → to_nat i | P[p] → 10 +ₙ p.y } }
val new_mixed : uint64 ⇒ mixed = fun i {
  if i % 3u64 =? 0u64 { A } else { if i % 3u64 =? 1u64 { N[i % 5u64] } else { P[diagonal i] } } }
type color = [ Red ; Green ; Blue ]
val next_color : color ⇒ color = fun c { case c { Red → Green | Green → Blue | Blue → Red } }

val _ : {} = test (fun i { i + 1u64 }) to_nat 1u64 28u64 (fun i { 2u64 * i % 7u64 })
val _ : {} = test (fun n { S[n] }) (fun n { n }) 0u64 25u64 (fun i { to_nat (i % 5u64) })
val _ : {} = test not (fun b { if b { 1 } else { 0 } }) 3u64 29u64 (fun i { i % 3u64 =? 0u64 })
val _ : {} = test next_color (fun c { case c { Red → 0 | Green → 1 | Blue → 2 } }) 2u64 27u64
               (fun i { if i % 3u64 =? 0u64 { Red } else { Blue } })
val _ : {} = test (fun p { diagonal (p.x + 1u64) }) sum 0u64 29u64 diagonal
val _ : {} = test next_mixed code 1u64 24u64 new_mixed

// Two parts of different arrays are copied, and so is a part that becomes an array.
val copies : ∀a, (a ⇒ nat) ⇒ (uint64 ⇒ a) ⇒ (uint64 ⇒ a) ⇒ {} = fun to f g {
  let a such that f : (uint64 ⇒ a);
  let t = array_init 1u64 20u64 f; let u = array_init 0u64 28u64 g;
  use min_init 1u64 20u64 f {}; use max_init 1u64 20u64 f {};
  use min_init 0u64 28u64 g {}; use max_init 0u64 28u64 g {};
  let e : aligned⟨a,9u64 - array_min t⟩ = Any[{}];
  let e' : aligned⟨a,8u64 - array_min u⟩ = Any[{}];
  use bounds_left t 1u64 20u64 {} 9u64 {} e; use bounds_right u 0u64 28u64 {} 8u64 {} e';
  let l = part_left t 9u64 e; let r = part_right u 8u64 e';
  show_all to (part_array l 1u64 8u64 {});
  show_all to (part_array r 8u64 28u64 {})
}
val _ : {} = copies to_nat (fun i { i }) (fun i { 2u64 * i % 7u64 })
val _ : {} = copies (fun b { if b { 1 } else { 0 } }) (fun i { i % 3u64 =? 0u64 }) (fun i { i % 2u64 =? 0u64 })

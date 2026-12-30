// Parts of arrays, for several types of elements, which are updated in place.
include lib.bool
include lib.nat
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.list
include lib.array
include lib.index
include lib.array_fill
include lib.array_part
include tests.compute.print

val rec show_from : ∀i a, indexes⟨i⟩ ⇒ nat ⇒ (a ⇒ nat) ⇒ array⟨i,a⟩ ⇒ i ⇒ {} = fun ix n f t k {
  case n {
    Zero → print "\n"
    S[n] → if inside t k { print_nat (f (array_get t k)); print " " } else { print "- " };
           show_from ix n f t (ix.shift k 1u64)
  }
}

// Change the elements from [k].
val rec change : ∀i a, ∀ix∈indexes⟨i⟩, (a ⇒ a) ⇒ nat ⇒ ∀lo hi∈i, between_part⟨i,a,lo,hi⟩ ⇒ i ⇒
    between_part⟨i,a,lo,hi⟩ = fun ix f n lo hi t k {
  case n {
    Zero → t
    S[n] →
      if ix.leq lo k && ix.leq k hi {
        use inside_bounds ix lo hi t k {} {};
        change ix f n lo hi (part_update t k (f (array_get t k))) (ix.shift k 1u64)
      } else { t }
  }
}

// Cut in 2^n pieces, change some elements of each of them, and join them.
val rec pieces : ∀i a, ∀ix∈indexes⟨i⟩, (a ⇒ a) ⇒ nat ⇒ ∀lo hi∈i, between_part⟨i,a,lo,hi⟩ ⇒
    between_part⟨i,a,lo,hi⟩ = fun ix f n lo hi t {
  case n {
    Zero → change ix f 3 lo hi t lo
    S[n] →
      let c = ix.shift lo (ix.dist lo hi / 16u64 * 8u64 + 7u64); let m = ix.shift c 1u64;
      if ix.leq lo c { if ix.leq hi c { change ix f 3 lo hi t lo } else {
        if ix.dist lo m % 8u64 =? 0u64 {
          use cut_after ix lo c hi {} {};
          let l = part_left ix lo c m hi t {} Any[{}]; let r = part_right ix lo c m hi t {} Any[{}];
          let l = pieces ix f n lo c l;
          let r = pieces ix f n m hi r;
          part_join ix lo c m hi l r {}
        } else { change ix f 3 lo hi t lo } }
      } else { change ix f 3 lo hi t lo }
  }
}

val test : ∀i a, ∀ix∈indexes⟨i⟩, (a ⇒ a) ⇒ (a ⇒ nat) ⇒ i ⇒ ∀lo hi∈i, (i ⇒ a) ⇒ {} =
  fun ix f to start lo hi g {
    if ix.leq lo hi {
      let t = ix.init lo hi g; use init_bounds ix lo hi g {};
      show_from ix 30 to t start;
      let v = part_array lo hi (pieces ix f 3 lo hi t);
      show_from ix 30 to v start;
      show_from ix 30 to (array_map f v) start
    } else { {} }
  }
val show_all : ∀a, (a ⇒ nat) ⇒ array⟨uint64,a⟩ ⇒ {} = fun f t { show_from index_u64 30 f t 0u64 }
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

val _ : {} = test index_u64 (fun i { i + 1u64 }) to_nat 0u64 1u64 28u64 (fun i { 2u64 * i % 7u64 })
val _ : {} = test index_u64 (fun n { S[n] }) (fun n { n }) 0u64 0u64 25u64 (fun i { to_nat (i % 5u64) })
val _ : {} = test index_u64 not (fun b { if b { 1 } else { 0 } }) 0u64 3u64 29u64 (fun i { i % 3u64 =? 0u64 })
val _ : {} = test index_u64 next_color (fun c { case c { Red → 0 | Green → 1 | Blue → 2 } }) 0u64 2u64 27u64
               (fun i { if i % 3u64 =? 0u64 { Red } else { Blue } })
val _ : {} = test index_u64 (fun p { diagonal (p.x + 1u64) }) sum 0u64 0u64 29u64 diagonal
val _ : {} = test index_u64 next_mixed code 0u64 1u64 24u64 new_mixed

// Two parts of different arrays are copied, and so is a part that becomes an array.
val copies : ∀a, (a ⇒ nat) ⇒ (uint64 ⇒ a) ⇒ (uint64 ⇒ a) ⇒ {} = fun to f g {
  let a such that f : (uint64 ⇒ a);
  let t = array_init 1u64 20u64 f; let u = array_init 0u64 28u64 g;
  use min_init 1u64 20u64 f {}; use max_init 1u64 20u64 f {};
  use min_init 0u64 28u64 g {}; use max_init 0u64 28u64 g {};
  let l = part_left index_u64 1u64 8u64 9u64 20u64 t {} Any[{}];
  let r = part_right index_u64 0u64 7u64 8u64 28u64 u {} Any[{}];
  show_all to (part_array 1u64 8u64 l);
  show_all to (part_array 8u64 28u64 r)
}
val _ : {} = copies to_nat (fun i { i }) (fun i { 2u64 * i % 7u64 })
val _ : {} = copies (fun b { if b { 1 } else { 0 } }) (fun i { i % 3u64 =? 0u64 }) (fun i { i % 2u64 =? 0u64 })

// The same with negative indexes.
val _ : {} = test index_i8 (fun i { i + 1u64 }) to_nat -12i8 -10i8 15i8 (fun i { index_i8.dist -10i8 i % 7u64 })

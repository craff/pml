// [update young r t]: the block of r is used again if it is in a minor heap, and otherwise
// there is a new block.
include lib.bool
include lib.nat
include lib.list
include lib.uint64
include lib.array
include tests.compute.print

val rec merge : ∀a, (a ⇒ a ⇒ bool) ⇒ list⟨a⟩ ⇒ list⟨a⟩ ⇒ list⟨a⟩ = fun cmp l1 l2 {
  case l1 {
    []     → l2
    x1::r1 → case l2 {
      []     → l1
      x2::r2 → if cmp x1 x2 { update young l1 (x1 :: merge cmp r1 l2) }
               else { update young l2 { x2 :: merge cmp l1 r2 } }
    }
  }
}
type halves⟨a⟩ = { left : list⟨a⟩; right : list⟨a⟩ }
val rec split : ∀a, list⟨a⟩ ⇒ list⟨a⟩ ⇒ list⟨a⟩ ⇒ halves⟨a⟩ = fun l left right {
  case l {
    []   → { left = left, right = right }
    x::r → split r (update young l (x::right)) left
  }
}
val rec msort : ∀a, nat ⇒ (a ⇒ a ⇒ bool) ⇒ nat ⇒ list⟨a⟩ ⇒ list⟨a⟩ = fun d cmp k l {
  case k {
    Zero → l
    S[k] →
      let h = split l [] []; let left = h.left; let right = h.right;
      case d {
        Zero → merge cmp (msort 0 cmp k left) (msort 0 cmp k right)
        S[d] → let left = parallel { msort d cmp k left };
               let right = msort d cmp k right;
               merge cmp (force left) right
      }
  }
}
val rec gen : ∀a, (uint64 ⇒ a) ⇒ nat ⇒ uint64 ⇒ list⟨a⟩ = fun f n x {
  case n { Zero → [] | S[n] → f x :: gen f n ((x * 1103u64 + 12345u64) % 65521u64) }
}
val rec display : ∀a, (a ⇒ uint64) ⇒ list⟨a⟩ ⇒ uint64 ⇒ {} = fun f l acc {
  case l {
    []   → print_nat (to_nat (acc % 50u64)); print "\n"
    x::l → display f l ((acc * 31u64 + f x) % 65521u64)
  }
}
close msort gen display

// Integers in the cells, blocks, or both.
type point = { x : uint64; y : uint64 }
type mixed = [ N of uint64 ; P of point ]
val key : mixed ⇒ uint64 = fun m { case m { N[i] → i | P[p] → p.y } }
val new_mixed : uint64 ⇒ mixed = fun i {
  if i % 2u64 =? 0u64 { N[i] } else { P[{x = 0u64, y = i}] } }
val _ : {} = display (fun x { x }) (msort 2 (fun x y { x ≤ y }) 10 (gen (fun x { x }) 1000 1u64)) 0u64
val _ : {} =
  display (fun p { p.x }) (msort 2 (fun p q { p.x ≤ q.x }) 10
                          (gen (fun x { { x = x, y = 1u64 } }) 1000 7u64)) 0u64
val _ : {} = display key (msort 2 (fun p q { key p ≤ key q }) 10 (gen new_mixed 1000 3u64)) 0u64

// A state which only changes in part, with an array.
type state = { t : array⟨uint64,uint64⟩; young : uint64; b : nat }
val put : array⟨uint64,uint64⟩ ⇒ uint64 ⇒ uint64 ⇒ array⟨uint64,uint64⟩ = fun t i x {
  if inside t i { update young t (array_set t i x) } else { t } }
val rec steps : nat ⇒ state ⇒ state = fun n s {
  case n {
    Zero → s
    S[n] → let young = s.young;
           let s = update young s { t = put s.t (young % 9u64) young, young = young + 1u64, b = s.b };
           steps n s
  }
}
close steps
val end_ : state = steps 200 { t = array_make 0u64 8u64 0u64, young = 0u64, b = 3 }
val _ : {} = print_nat (to_nat (end_.young % 60u64) +ₙ end_.b); print "\n"
val _ : {} = display (fun x { x }) (array_get end_.t 4u64 :: []) 0u64

// A variable with this name.
type box = { v : uint64 }
val next : box ⇒ box = fun young { update (young) { v = young.v + 1u64 } }
val _ : {} = print_nat (to_nat (next (next { v = 1u64 })).v); print "\n"

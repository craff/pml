// Tasks that update the parts of an array, or other values that only they use.
include lib.bool
include lib.nat
include lib.uint64
include lib.array
include lib.uint64_proofs
include lib.uint64_order
include lib.index
include lib.array_part
include tests.compute.print

val put : ∀a, array⟨uint64,a⟩ ⇒ uint64 ⇒ a ⇒ array⟨uint64,a⟩ = fun t i x {
  if inside t i { array_update t i x } else { t } }

// Change the elements of [t] from the index [i].
val rec change : ∀a, (a ⇒ uint64 ⇒ a) ⇒ nat ⇒ ∀lo hi∈uint64, between_part⟨uint64,a,lo,hi⟩ ⇒ uint64 ⇒
    between_part⟨uint64,a,lo,hi⟩ =
  fun f k lo hi t i {
    case k {
      Zero → t
      S[k] →
        if lo ≤ i && i ≤ hi {
          use inside_bounds index_u64 lo hi t i {} {};
          let x = f (array_get t i) i;
          change f k lo hi (part_update t i x) (i + 1u64)
        } else { t }
    }
  }
// The same for all the elements, with 2^n tasks.
val rec tasks : ∀a, (a ⇒ uint64 ⇒ a) ⇒ nat ⇒ ∀lo hi∈uint64, between_part⟨uint64,a,lo,hi⟩ ⇒
    between_part⟨uint64,a,lo,hi⟩ =
  fun f n lo hi t {
    let ix = index_u64;
    case n {
      Zero → change f 100 lo hi t lo
      S[n] →
        let c = lo + (hi - lo) / 16u64 * 8u64 + 7u64; let m = ix.shift c 1u64;
        if ix.leq lo c { if ix.leq hi c { change f 100 lo hi t lo } else { if (m - lo) % 8u64 =? 0u64 {
          use cut_after ix lo c hi {} {};
          let l = part_left ix lo c m hi t {} Any[{}]; let r = part_right ix lo c m hi t {} Any[{}];
          let l = parallel { tasks f n lo c l };
          let r = tasks f n m hi r;
          let l = force l;
          part_join ix lo c m hi l r {}
        } else { change f 100 lo hi t lo } }
        } else { change f 100 lo hi t lo }
    }
  }
val rec times : ∀a, (a ⇒ uint64 ⇒ a) ⇒ nat ⇒ ∀lo hi∈uint64, between_part⟨uint64,a,lo,hi⟩ ⇒
    between_part⟨uint64,a,lo,hi⟩ = fun f k lo hi t {
  case k { Zero → t | S[k] → times f k lo hi (tasks f 4 lo hi t) } }
val all_times : ∀a, (a ⇒ uint64 ⇒ a) ⇒ nat ⇒ (uint64 ⇒ a) ⇒ array⟨uint64,a⟩ = fun f k g {
  use min_init 0u64 1023u64 g {}; use max_init 0u64 1023u64 g {};
  part_array 0u64 1023u64 (times f k 0u64 1023u64 (array_init 0u64 1023u64 g)) }
val rec sum : ∀a, (a ⇒ uint64) ⇒ array⟨uint64,a⟩ ⇒ nat ⇒ uint64 ⇒ uint64 ⇒ uint64 =
  fun f t k i acc {
    case k {
      Zero → acc
      S[k] → if inside t i { sum f t k (i + 1u64) ((acc * 31u64 + f (array_get t i)) % 65521u64) }
             else { acc }
    }
  }
close change tasks all_times sum
val print_sum : ∀a, (a ⇒ uint64) ⇒ array⟨uint64,a⟩ ⇒ {} = fun f t {
  let n = sum f t 1100 0u64 0u64;
  print_nat (to_nat (n / 1000u64)); print " "; print_nat (to_nat (n % 1000u64 / 10u64)); print "\n" }

// Numbers in the array, or blocks.
type point = {x : uint64; y : uint64}
val new_point : uint64 ⇒ point = fun i { {x = i, y = 1u64} }
val exchange : point ⇒ uint64 ⇒ point = fun p i { {x = p.y + i, y = p.x} }
val point_sum : point ⇒ uint64 = fun p { p.x + 3u64 * p.y }
val _ : {} =
  print_sum (fun n { n }) (all_times (fun n i { n * 3u64 + i }) 5 (fun _ { 1u64 }));
  print_sum point_sum (all_times exchange 5 new_point);
  print_sum (fun b { if b { 1u64 } else { 0u64 } })
    (all_times (fun b i { if b { i % 3u64 =? 0u64 } else { true } }) 5 (fun i { i % 5u64 =? 1u64 }))

// A record and an array that are not parts of another one.
type state = {arr : array⟨uint64,uint64⟩; n : uint64}
val rec steps : nat ⇒ state ⇒ state = fun k s {
  case k {
    Zero → s
    S[k] → let i = s.n; let t = put s.arr (i % 8u64) i; steps k (update s {arr = t, n = i + 1u64})
  }
}
val rec many : nat ⇒ uint64 ⇒ uint64 = fun k acc {
  case k {
    Zero → acc
    S[k] →
      let s = steps 5 {arr = array_make 0u64 7u64 0u64, n = acc};
      let a = parallel { steps 20 s };
      let n = many k ((acc * 7u64 + 1u64) % 1000u64);
      let s = steps 10 (force a);
      (n + s.n + sum (fun n { n }) s.arr 8 0u64 0u64) % 65521u64
  }
}
val _ : {} = print_nat (to_nat (many 60 1u64 % 100u64)); print "\n"

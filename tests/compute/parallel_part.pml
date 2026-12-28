// Tasks that update the parts of an array, or other values that only they use.
include lib.bool
include lib.nat
include lib.uint64
include lib.array
include lib.uint64_proofs
include lib.uint64_order
include lib.array_part
include tests.compute.print

val put : ∀a, array⟨uint64,a⟩ ⇒ uint64 ⇒ a ⇒ array⟨uint64,a⟩ = fun t i x {
  if inside t i { array_update t i x } else { t } }

// Change the elements of [t] from the index [i].
val rec change : ∀a, (a ⇒ uint64 ⇒ a) ⇒ nat ⇒ ∀lo hi∈uint64, between_part⟨a,lo,hi⟩ ⇒ uint64 ⇒
    between_part⟨a,lo,hi⟩ =
  fun f k lo hi t i {
    case k {
      Zero → t
      S[k] →
        if lo ≤ i && i ≤ hi {
          use inside_bounds lo hi t i {} {};
          let x = f (part_get t i) i; use min_part t i x; use max_part t i x;
          change f k lo hi (part_update t i x) (i + 1u64)
        } else { t }
    }
  }
// The same for all the elements, with 2^n tasks.
val rec tasks : ∀a, (a ⇒ uint64 ⇒ a) ⇒ nat ⇒ ∀lo hi∈uint64, between_part⟨a,lo,hi⟩ ⇒
    between_part⟨a,lo,hi⟩ =
  fun f n lo hi t {
    let a such that t : part⟨a⟩;
    case n {
      Zero → change f 100 lo hi t lo
      S[n] →
        let m = lo + (hi - lo) / 16u64 * 8u64 + 8u64;
        if (lo < m && m ≤ hi) && (m - lo) % 8u64 =? 0u64 {
          use lt_leq lo m {};
          let e : aligned⟨a,m - array_min t⟩ = Any[{}];
          use bounds_left t lo hi {} m {} e; use bounds_right t lo hi {} m {} e;
          let l = part_left t m e; let r = part_right t m e;
          let l = parallel { tasks f n lo (m - 1u64) l };
          let r = tasks f n m hi r;
          let l = force l;
          use bounds_join l r lo m hi {} {} {} {};
          part_join l r lo m hi {} {} {}
        } else { change f 100 lo hi t lo }
    }
  }
val rec times : ∀a, (a ⇒ uint64 ⇒ a) ⇒ nat ⇒ ∀lo hi∈uint64, between_part⟨a,lo,hi⟩ ⇒
    between_part⟨a,lo,hi⟩ = fun f k lo hi t {
  case k { Zero → t | S[k] → times f k lo hi (tasks f 4 lo hi t) } }
val all_times : ∀a, (a ⇒ uint64 ⇒ a) ⇒ nat ⇒ (uint64 ⇒ a) ⇒ array⟨uint64,a⟩ = fun f k g {
  use min_init 0u64 1023u64 g {}; use max_init 0u64 1023u64 g {};
  part_array (times f k 0u64 1023u64 (array_init 0u64 1023u64 g)) 0u64 1023u64 {} }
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

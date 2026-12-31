// Loops that allocate and write in blocks that a GC may move.
include lib.bool
include lib.nat
include lib.uint64
include lib.array
include tests.compute.print

type point = {x : uint64; y : uint64}
type tab = array⟨uint64,point⟩

val put : tab ⇒ uint64 ⇒ point ⇒ tab = fun t i p {
  if inside t i { array_update t i p } else { t } }
val move : point ⇒ uint64 ⇒ point = fun p i { {x = p.x + i, y = p.y + 1u64} }

// Two arrays, that are both written after each allocation.
type tabs = {t : tab; u : tab}
val rec fill : nat ⇒ tab ⇒ tab ⇒ uint64 ⇒ tabs = fun n t u i {
  case n {
    Zero → {t, u}
    S[n] →
      let j = i % 50u64;
      if inside t j { if inside u j {
        let p = array_get t j; let q = array_get u j;
        let t = put t j (move p i);
        let u = put u j (move q (i % 3u64));
        fill n t u (i + 1u64)
      } else { {t, u} } } else { {t, u} }
  }
}
val rec sum : nat ⇒ tab ⇒ uint64 ⇒ uint64 ⇒ uint64 = fun n t i a {
  case n {
    Zero → a
    S[n] → if inside t i { let p = array_get t i; sum n t (i + 1u64) (a * 3u64 + p.x + p.y) }
           else { a }
  }
}

// The result of an exit of the loop is a block that is written later.
val rec blocks : nat ⇒ tab ⇒ uint64 ⇒ tab = fun n t i {
  case n {
    Zero → t
    S[n] →
      let p = {x = i, y = 0u64};
      let t = if i % 2u64 =? 0u64 { put t (i % 50u64) p } else { put t 0u64 (move p i) };
      blocks n (put t 1u64 (move p 1u64)) (i + 1u64)
  }
}
close fill blocks sum

val make : {} ⇒ tab = fun _ { array_init 0u64 49u64 (fun i { {x = i, y = i} }) }
val test : nat ⇒ {} = fun n {
  let r = fill n (make {}) (make {}) 0u64;
  let t = blocks n r.t 5u64;
  print_nat (to_nat (sum 50 t 0u64 0u64 % 60u64)); print " ";
  print_nat (to_nat (sum 50 r.u 0u64 0u64 % 60u64)); print "\n"
}
val _ : {} = test 300; test 301

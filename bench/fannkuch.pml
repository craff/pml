// Fannkuch, as in the shootout, with a recursive function that gives all the permutations.
// For each of them, how many times can we reverse the first elements, as many as the first one
// says, before it is 0?
include lib.bool
include lib.uint64
include lib.array
include lib.uint64_rec

type perm = array⟨uint64,uint64⟩
val get : perm ⇒ uint64 ⇒ uint64 = fun t i { if inside t i { array_get t i } else { 0u64 } }
val put : perm ⇒ uint64 ⇒ uint64 ⇒ perm = fun t i x {
  if inside t i { array_update t i x } else { t } }

// The loops stop at an index which is not in the array: there is one test for each index.
// Copy the elements before [d].
val rec #loop copy : ∀o, sized64⟨o⟩ ⇒ perm ⇒ perm ⇒ perm = fun d t u {
  case d {
    0u64 → u
    d + 1u64 →
      let i = d.int;
      if inside t i && inside u i { copy d t (array_update u i (array_get t i)) } else { u }
  }
}
// Reverse the elements between [i] and [j], with [d] exchanges.
val rec #loop reverse : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ uint64 ⇒ perm ⇒ perm = fun d i j t {
  case d {
    0u64 → t
    d + 1u64 →
      if inside t i && inside t j {
        let x = array_get t i; let y = array_get t j;
        use inside_set t i y j;
        reverse d (i + 1u64) (j - 1u64) (array_update (array_update t i y) j x)
      } else { t }
  }
}
type flipped = { count : uint64 ; perm : perm }
// The number of steps is at most [n].
val rec #loop flips : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ perm ⇒ flipped = fun n count t {
  case n {
    0u64 → { count = count, perm = t }
    n + 1u64 →
      let x = get t 0u64;
      if x =? 0u64 { { count = count, perm = t } } else {
        flips n (count + 1u64) (reverse (sized ((x + 1u64) / 2u64)) 0u64 x t) }
  }
}
// Move the first element after the [d] next ones.
val rec #loop shift : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ uint64 ⇒ perm ⇒ perm = fun d i x t {
  case d {
    0u64 → put t i x
    d + 1u64 →
      let j = i + 1u64;
      if inside t i && inside t j { shift d j x (array_update t i (array_get t j)) } else { t }
  }
}

type state = { p : perm ; q : perm ; max : uint64 ; sum : uint64 ; even : bool }
val visit : uint64 ⇒ state ⇒ state = fun size s {
  let p = s.p;
  // there are always less than 2^6 steps
  let f = flips (sized 64u64) 0u64 (copy (sized size) p s.q);
  let n = f.count;
  { p = p, q = f.perm, max = if s.max < n { n } else { s.max },
    sum = if s.even { s.sum + n } else { s.sum - n }, even = not s.even }
}
val rec #loop times : ∀o, sized64⟨o⟩ ⇒ (state ⇒ state) ⇒ state ⇒ state = fun n f s {
  case n { 0u64 → s | n + 1u64 → times n f (f s) }
}
// All the permutations of the [d + 1] first elements.
val rec perms : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ state ⇒ state = fun d size s {
  case d {
    0u64 → visit size s
    m + 1u64 →
      let d = m.int + 1u64;
      times (sized (d + 1u64)) (fun s {
        let s = perms m size s;
        { p = shift (sized d) 0u64 (get s.p 0u64) s.p, q = s.q, max = s.max,
          sum = s.sum, even = s.even } }) s
  }
}
val rec print_digits : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ {} = fun k n {
  case k {
    0u64 → {}
    k + 1u64 → if n =? 0u64 { {} } else {
      print_digits k (n / 2u64);
      if n % 2u64 =? 0u64 { print "0" } else { print "1" } }
  }
}
close copy reverse flips shift times perms print_digits sized
val main : {} =
  let id = fun i { i };
  let s = perms (sized 9u64) 10u64 { p = array_init 0u64 9u64 id, q = array_init 0u64 9u64 id,
                              max = 0u64, sum = 0u64, even = true };
  print_digits (sized 64u64) s.max; print "\n"; print_digits (sized 64u64) s.sum; print "\n"

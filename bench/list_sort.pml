// The sort of lists of the standard library of OCaml (List.sort), on 2^20 machine integers:
// no list is split, the lists of 2 or 3 elements are sorted by cases, and the merges are tail
// recursive, in one order or in the other.
include lib.bool
include lib.nat
include lib.list
include lib.uint64

val rec rev_app : list⟨uint64⟩ ⇒ list⟨uint64⟩ ⇒ list⟨uint64⟩ = fun l acc {
  case l { [] → acc | x::l → rev_app l (x::acc) }
}
val rec rev_merge : list⟨uint64⟩ ⇒ list⟨uint64⟩ ⇒ list⟨uint64⟩ ⇒ list⟨uint64⟩ = fun l1 l2 acc {
  case l1 {
    []     → rev_app l2 acc
    x1::r1 → case l2 {
      []     → rev_app l1 acc
      x2::r2 → if x1 ≤ x2 { rev_merge r1 l2 (x1::acc) } else { rev_merge l1 r2 (x2::acc) }
    }
  }
}
val rec rev_merge_rev : list⟨uint64⟩ ⇒ list⟨uint64⟩ ⇒ list⟨uint64⟩ ⇒ list⟨uint64⟩ =
  fun l1 l2 acc {
    case l1 {
      []     → rev_app l2 acc
      x1::r1 → case l2 {
        []     → rev_app l1 acc
        x2::r2 → if x1 ≤ x2 { rev_merge_rev l1 r2 (x2::acc) }
                 else { rev_merge_rev r1 l2 (x1::acc) }
      }
    }
  }

// The first elements of a list, sorted, and the other ones.
type sorted = { s : list⟨uint64⟩; rest : list⟨uint64⟩ }
val none : list⟨uint64⟩ ⇒ sorted = fun l { { s = [], rest = l } }

val sort2 : list⟨uint64⟩ ⇒ sorted = fun l {
  case l { [] → none l | x1::l1 → case l1 { [] → none l | x2::rest →
    let s : list⟨uint64⟩ = if x1 ≤ x2 { x1::x2::[] } else { x2::x1::[] };
    { s = s, rest = rest } } }
}
val rev_sort2 : list⟨uint64⟩ ⇒ sorted = fun l {
  case l { [] → none l | x1::l1 → case l1 { [] → none l | x2::rest →
    let s : list⟨uint64⟩ = if x1 ≤ x2 { x2::x1::[] } else { x1::x2::[] };
    { s = s, rest = rest } } }
}
val sort3 : list⟨uint64⟩ ⇒ sorted = fun l {
  case l { [] → none l | x1::l1 → case l1 { [] → none l | x2::l2 →
    case l2 { [] → none l | x3::rest →
      let s : list⟨uint64⟩ =
        if x1 ≤ x2 {
          if x2 ≤ x3 { x1::x2::x3::[] } else {
            if x1 ≤ x3 { x1::x3::x2::[] } else { x3::x1::x2::[] } }
        } else {
          if x1 ≤ x3 { x2::x1::x3::[] } else {
            if x2 ≤ x3 { x2::x3::x1::[] } else { x3::x2::x1::[] } }
        };
      { s = s, rest = rest } } } }
}
val rev_sort3 : list⟨uint64⟩ ⇒ sorted = fun l {
  case l { [] → none l | x1::l1 → case l1 { [] → none l | x2::l2 →
    case l2 { [] → none l | x3::rest →
      let s : list⟨uint64⟩ =
        if x1 ≤ x2 {
          if x2 ≤ x3 { x3::x2::x1::[] } else {
            if x1 ≤ x3 { x2::x3::x1::[] } else { x2::x1::x3::[] } }
        } else {
          if x1 ≤ x3 { x3::x1::x2::[] } else {
            if x2 ≤ x3 { x1::x3::x2::[] } else { x1::x2::x3::[] } }
        };
      { s = s, rest = rest } } } }
}

// Sort the n first elements of l, in the reverse order if rev is true. n is less than 2^k.
val rec sort_first : nat ⇒ bool ⇒ uint64 ⇒ list⟨uint64⟩ ⇒ sorted = fun k rev n l {
  if n =? 2u64 { if rev { rev_sort2 l } else { sort2 l } } else {
    if n =? 3u64 { if rev { rev_sort3 l } else { sort3 l } } else {
      case k {
        Zero → none l
        S[k] →
          let n1 = n / 2u64;
          if rev {
            let r1 = sort_first k false n1 l;
            let r2 = sort_first k false (n - n1) r1.rest;
            { s = rev_merge r1.s r2.s [], rest = r2.rest }
          } else {
            let r1 = sort_first k true n1 l;
            let r2 = sort_first k true (n - n1) r1.rest;
            { s = rev_merge_rev r1.s r2.s [], rest = r2.rest }
          }
      }
    }
  }
}
val rec length : list⟨uint64⟩ ⇒ uint64 ⇒ uint64 = fun l n {
  case l { [] → n | _::l → length l (n + 1u64) }
}
val sort_list : list⟨uint64⟩ ⇒ list⟨uint64⟩ = fun l {
  let n = length l 0u64;
  if n < 2u64 { l } else { (sort_first 64 false n l).s }
}

// Add 2^k elements to l.
type state = { x : uint64; l : list⟨uint64⟩ }
val rec gen : nat ⇒ state ⇒ state = fun k s {
  case k {
    Zero → { x = (s.x * 1103515245u64 + 12345u64) % 2147483648u64, l = s.x :: s.l }
    S[k] → gen k (gen k s)
  }
}
val rec hash : list⟨uint64⟩ ⇒ uint64 ⇒ uint64 = fun l acc {
  case l { [] → acc | x::l → hash l ((acc * 31u64 + x) % 1099511627776u64) }
}
val rec print_digits : nat ⇒ uint64 ⇒ {} = fun k n {
  case k {
    Zero → {}
    S[k] → if n =? 0u64 { {} } else {
      print_digits k (n / 2u64);
      if n % 2u64 =? 0u64 { print "0" } else { print "1" } }
  }
}
close sort_list gen hash print_digits
val rec loop : nat ⇒ list⟨uint64⟩ ⇒ uint64 ⇒ uint64 = fun n l acc {
  case n { Zero → acc | S[n] → loop n l (hash (sort_list l) acc) }
}
val main : {} = print_digits 64 (loop 3 (gen 20 { x = 1u64, l = [] }).l 0u64); print "\n"

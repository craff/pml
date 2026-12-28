// Operations on arrays that are defined with the primitives: iteration and
// comparison. The indexes have the type uint64.
include lib.bool
include lib.comparison
include lib.nat
include lib.uint64
include lib.array

// Number of elements, modulo 2^64.
val array_size : ∀a, array⟨uint64,a⟩ ⇒ uint64 = fun t { array_max t - array_min t + 1u64 }

val is_empty : ∀a, array⟨uint64,a⟩ ⇒ bool = fun t { array_max t < array_min t }

//// Iteration ///////////////////////////////////////////////////////////////

// The interval is divided by two at each step, so its size is 1 after 64 steps.
val depth : nat = 65
val middle64 : uint64 ⇒ uint64 ⇒ uint64 = fun lo hi { lo + (hi - lo) / 2u64 }

val rec fold_range : ∀a b, nat ⇒ (b ⇒ a ⇒ b) ⇒ array⟨uint64,a⟩ ⇒ uint64 ⇒ uint64 ⇒ b ⇒ b =
  fun n f t lo hi acc {
    case n {
      Zero → acc
      S[n] →
        if lo < hi {
          let mid = middle64 lo hi;
          fold_range n f t (mid + 1u64) hi (fold_range n f t lo mid acc)
        } else {
          if inside t lo { f acc (array_get t lo) } else { acc }
        }
    }
  }
// The elements are taken in the order of the indexes.
val array_fold : ∀a b, (b ⇒ a ⇒ b) ⇒ b ⇒ array⟨uint64,a⟩ ⇒ b = fun f acc t {
  if is_empty t { acc } else { fold_range depth f t (array_min t) (array_max t) acc } }
val array_iter : ∀a, (a ⇒ {}) ⇒ array⟨uint64,a⟩ ⇒ {} = fun f t {
  array_fold (fun u x { f x }) {} t }

//// Comparison //////////////////////////////////////////////////////////////

// Compare the elements of two arrays, from the indexes [i] and [j], until the distance [d].
val rec compare_range : ∀a, nat ⇒ (a ⇒ a ⇒ cmp) ⇒ array⟨uint64,a⟩ ⇒ array⟨uint64,a⟩ ⇒
    uint64 ⇒ uint64 ⇒ uint64 ⇒ cmp =
  fun n f t u i j d {
    case n {
      Zero → Eq
      S[n] →
        if 0u64 < d {
          let h = d / 2u64; let k = h + 1u64;
          case compare_range n f t u i j h {
            Ls → Ls
            Gr → Gr
            Eq → compare_range n f t u (i + k) (j + k) (d - k)
          }
        } else {
          if inside t i && inside u j { f (array_get t i) (array_get u j) } else { Eq }
        }
    }
  }
// Lexicographic order of the elements. The indexes are not compared.
val array_compare : ∀a, (a ⇒ a ⇒ cmp) ⇒ array⟨uint64,a⟩ ⇒ array⟨uint64,a⟩ ⇒ cmp = fun f t u {
  if is_empty t { if is_empty u { Eq } else { Ls } } else {
    if is_empty u { Gr } else {
      let n = array_max t - array_min t; let m = array_max u - array_min u;
      case compare_range depth f t u (array_min t) (array_min u) (if n ≤ m { n } else { m }) {
        Ls → Ls
        Gr → Gr
        Eq → if n < m { Ls } else { if m < n { Gr } else { Eq } }
      }
    }
  }
}
val array_equal : ∀a, (a ⇒ a ⇒ cmp) ⇒ array⟨uint64,a⟩ ⇒ array⟨uint64,a⟩ ⇒ bool = fun f t u {
  if array_size t =? array_size u {
    case array_compare f t u { Eq → true | Ls → false | Gr → false }
  } else { false }
}

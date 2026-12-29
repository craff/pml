include lib.nat
include lib.bool
include lib.list

// Tasks that need the results of other ones: many stacks wait at the same time.
type task = parallel⟨nat⟩
type tasks = list⟨task⟩

val rec range : nat ⇒ list⟨nat⟩ = fun n { case n { 0 → [] | S[p] → n :: range p } }
val rec sum : tasks ⇒ nat ⇒ nat = fun l acc {
  case l { [] → acc | x::l → sum l ((force x + acc) % 7) }
}
val rec slow : nat ⇒ nat = fun n {
  case n { 0 → 1 | S[p] → (slow p + slow p) % 7 }
}

// All the tasks need the same value.
val rec same : task ⇒ list⟨nat⟩ ⇒ tasks = fun x l {
  case l { [] → [] | n::l → (parallel { (force x + n) % 7 }) :: same x l }
}

// Each task needs the previous one, and the last one is forced first.
val rec chain : task ⇒ list⟨nat⟩ ⇒ task = fun x l {
  case l { [] → x | n::l → chain (parallel { (force x + n) % 7 }) l }
}

// Each value of a row needs the one on its left, and the one above.
val rec row : task ⇒ tasks ⇒ tasks = fun left above {
  case above {
    []   → []
    x::l →
      let y = parallel { (slow 3 + force left + force x) % 7 };
      y :: row y l
  }
}
val rec grid : nat ⇒ tasks ⇒ tasks = fun n l {
  case n { 0 → l | S[p] → grid p (row (parallel { n % 7 }) l) }
}

// The tasks wait with a lot of frames in their stacks.
val rec deep : nat ⇒ task ⇒ nat = fun n x {
  case n { 0 → force x | S[p] → S[deep p x] % 7 }
}
val rec deeps : task ⇒ list⟨nat⟩ ⇒ tasks = fun x l {
  case l { [] → [] | n::l → (parallel { deep (30 * n) x }) :: deeps x l }
}

// A sort that starts tasks on both sides.
val rec split : list⟨nat⟩ ⇒ list⟨nat⟩ × list⟨nat⟩ = fun l {
  case l {
    []   → ([], [])
    x::l → case l {
      []   → (x :: [], [])
      y::l → let (a, b) = split l; (x :: a, y :: b)
    }
  }
}
val rec merge : nat ⇒ list⟨nat⟩ ⇒ list⟨nat⟩ ⇒ list⟨nat⟩ = fun n l m {
  case n {
    0    → l
    S[n] → case l {
      []   → m
      x::k → case m {
        []   → l
        y::q → if leq x y { x :: merge n k m } else { y :: merge n l q }
      }
    }
  }
}
val rec msort : nat ⇒ list⟨nat⟩ ⇒ list⟨nat⟩ = fun d l {
  case d {
    0    → l
    S[d] →
      let (a, b) = split l;
      let a = parallel { msort d a };
      let b = parallel { msort d b };
      merge 64 (force a) (force b)
  }
}
val rec mixed : nat ⇒ list⟨nat⟩ = fun n {
  case n { 0 → [] | S[p] → ((n * 5) % 17) :: mixed p }
}
val rec sorted : nat ⇒ list⟨nat⟩ ⇒ nat = fun x l {
  case l { [] → 1 | y::l → if leq x y { sorted y l } else { 0 } }
}

close range sum slow same chain grid deeps msort mixed sorted
val main : {} =
  let l = range 100;
  println_nat (sum (same (parallel { slow 8 }) l) 0);
  println_nat (force (chain (parallel { slow 9 }) l));
  println_nat (sum (grid 12 (same (parallel { 1 }) (range 12))) 0);
  println_nat (sum (deeps (parallel { slow 10 }) (range 12)) 0);
  println_nat (sorted 0 (msort 6 (mixed 64)))

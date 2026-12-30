// Square root of the greatest eigenvalue of tA × A, for the infinite matrix
// A(i,j) = 1 / ((i+j)(i+j+1)/2 + i+1), limited to its first lines and columns.
include lib.bool
include lib.nat
include lib.uint64
include lib.uint64_rec
include lib.array
include lib.float64

type vector = array⟨uint64,float64⟩

val size : uint64 = 1000u64
val a : uint64 ⇒ uint64 ⇒ float64 = fun i j {
  1f64 /ᶠ f64_of_u64 ((i + j) * (i + j + 1u64) / 2u64 + i + 1u64)
}
val rec #loop row : ∀o, sized64⟨o⟩ ⇒ vector ⇒ uint64 ⇒ uint64 ⇒ float64 ⇒ float64 = fun d v i j s {
  case d {
    0u64 → s
    p + 1u64 → if inside v j { row p v i (j + 1u64) (s +ᶠ a i j *ᶠ array_get v j) } else { s }
  }
}
val rec #loop column : ∀o, sized64⟨o⟩ ⇒ vector ⇒ uint64 ⇒ uint64 ⇒ float64 ⇒ float64 = fun d v i j s {
  case d {
    0u64 → s
    p + 1u64 → if inside v j { column p v i (j + 1u64) (s +ᶠ a j i *ᶠ array_get v j) } else { s }
  }
}
val rec #loop dot : ∀o, sized64⟨o⟩ ⇒ vector ⇒ vector ⇒ uint64 ⇒ float64 ⇒ float64 = fun d u v i s {
  case d {
    0u64 → s
    p + 1u64 → if inside u i && inside v i {
        dot p u v (i + 1u64) (s +ᶠ array_get u i *ᶠ array_get v i)
      } else { s }
  }
}
val mult : vector ⇒ vector = fun v {
  array_init 0u64 (size - 1u64) (fun i { row (sized size) v i 0u64 0f64 })
}
val mult_t : vector ⇒ vector = fun v {
  array_init 0u64 (size - 1u64) (fun i { column (sized size) v i 0u64 0f64 })
}
val rec steps : nat ⇒ vector ⇒ vector ⇒ { u : vector ; v : vector } = fun n u v {
  case n {
    Zero → { u = u, v = v }
    S[n] → let v = mult_t (mult u); steps n (mult_t (mult v)) v
  }
}
val print_digit : uint64 ⇒ {} = fun d {
  if d < 5u64 {
    if d < 2u64 { if d =? 0u64 { print "0" } else { print "1" } }
    else { if d =? 2u64 { print "2" } else { if d =? 3u64 { print "3" } else { print "4" } } }
  } else {
    if d < 7u64 { if d =? 5u64 { print "5" } else { print "6" } }
    else { if d =? 7u64 { print "7" } else { if d =? 8u64 { print "8" } else { print "9" } } }
  }
}
val rec print_digits : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ {} = fun k n {
  case k {
    0u64 → {}
    k + 1u64 →
      if 10u64 ≤ n { print_digits k (n / 10u64) } else { {} };
      print_digit (n % 10u64)
  }
}
close size row column dot steps print_digits print_digit sized
val main : {} =
  let one = array_make 0u64 (size - 1u64) 1f64;
  let r = steps 10 one one;
  let vbv = dot (sized size) r.u r.v 0u64 0f64;
  let vv  = dot (sized size) r.v r.v 0u64 0f64;
  print_digits (sized 20u64) (f64_to_u64 (f64_sqrt (vbv /ᶠ vv) *ᶠ 1e15f64)); print "\n"

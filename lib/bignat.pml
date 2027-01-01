// Natural numbers without limit: lists of digits in base 2³², the lowest one first. There may be
// zeros at the end.
include lib.bool
include lib.comparison
include lib.nat
include lib.list
include lib.uint64
include lib.uint64_rec

type bignat = list⟨uint64⟩

val base : pos64 = 4294967296u64
val low32 : uint64 ⇒ uint64 = fun x { x % base }
val high32 : uint64 ⇒ uint64 = fun x { x / base }

val big_of_u64 : uint64 ⇒ bignat = fun x { low32 x :: high32 x :: [] }

// l * k + c, where [k] and [c] are smaller than 2³².
val rec big_mul_add : bignat ⇒ uint64 ⇒ uint64 ⇒ bignat = fun l k c {
  case l {
    []     → if c =? 0u64 { [] } else { c :: [] }
    x :: l → let y = x * k + c; low32 y :: big_mul_add l k (high32 y)
  }
}

val rec big_is_zero : bignat ⇒ bool = fun l {
  case l { [] → true | x :: l → if x =? 0u64 { big_is_zero l } else { false } }
}

// The highest digits decide: [c] is the result for the lowest ones.
val rec big_compare_from : bignat ⇒ bignat ⇒ cmp ⇒ cmp = fun a b c {
  case (a, b) {
    ([], _)            → if big_is_zero b { c } else { Ls }
    (x :: a1, [])      → if big_is_zero a { c } else { Gr }
    (x :: a1, y :: b1) → big_compare_from a1 b1 (if x < y { Ls } else { if x =? y { c } else { Gr } })
  }
}
val big_compare : bignat ⇒ bignat ⇒ cmp = fun a b { big_compare_from a b Eq }

// a + b + c
val rec big_add_carry : bignat ⇒ bignat ⇒ uint64 ⇒ bignat = fun a b c {
  case (a, b) {
    ([], _)            → big_mul_add b 1u64 c
    (x :: a1, [])      → big_mul_add a 1u64 c
    (x :: a1, y :: b1) → let z = x + y + c; low32 z :: big_add_carry a1 b1 (high32 z)
  }
}
val big_add : bignat ⇒ bignat ⇒ bignat = fun a b { big_add_carry a b 0u64 }

val first_digit : bignat ⇒ uint64 ⇒ uint64 = fun b c { case b { [] → c | y :: _ → y + c } }
val other_digits : bignat ⇒ bignat = fun b { case b { [] → [] | _ :: b → b } }
// a - b - c, when it is positive.
val rec big_sub_carry : bignat ⇒ bignat ⇒ uint64 ⇒ bignat = fun a b c {
  case a {
    []      → []
    x :: a1 →
      let y = first_digit b c; let b1 = other_digits b;
      if y ≤ x { x - y :: big_sub_carry a1 b1 0u64 }
      else { x + base - y :: big_sub_carry a1 b1 1u64 }
  }
}
val big_sub : bignat ⇒ bignat ⇒ bignat = fun a b { big_sub_carry a b 0u64 }

val rec #loop zeros : ∀o, sized64⟨o⟩ ⇒ bignat ⇒ bignat = fun n l {
  case n { 0u64 → l | p + 1u64 → let l : bignat = 0u64 :: l; zeros p l }
}
// l * 2ⁿ
val big_shift : bignat ⇒ uint64 ⇒ bignat = fun l n {
  zeros (sized (n / 32u64)) (big_mul_add l (u64_shl 1u64 (n % 32u64)) 0u64)
}

val rec #loop mul_times : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ bignat ⇒ bignat = fun n k l {
  case n { 0u64 → l | p + 1u64 → mul_times p k (big_mul_add l k 0u64) }
}
// l * 10ⁿ
val big_mul_pow10 : bignat ⇒ uint64 ⇒ bignat = fun l n {
  mul_times (sized (n % 9u64)) 10u64 (mul_times (sized (n / 9u64)) 1000000000u64 l)
}

val rec bits_loop : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ uint64 ⇒ uint64 = fun d x n {
  case d {
    0u64 → n
    p + 1u64 → if x =? 0u64 { n } else { bits_loop p (u64_shr x 1u64) (n + 1u64) }
  }
}
// Number of bits of a number.
val bit_size : uint64 ⇒ uint64 = fun x { bits_loop (sized 64u64) x 0u64 }

val rec big_size_from : bignat ⇒ uint64 ⇒ uint64 ⇒ uint64 = fun l n s {
  case l {
    []     → s
    x :: l → big_size_from l (n + 32u64) (if x =? 0u64 { s } else { n + bit_size x })
  }
}
val big_size : bignat ⇒ uint64 = fun l { big_size_from l 0u64 0u64 }

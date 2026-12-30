// Conversions between floating point numbers and strings.
//
// In decimal, a number is written with the smallest number of digits such that reading them gives
// the same number, and the closest ones (Steele and White; Burger and Dybvig). Reading gives the
// nearest number, for any number of digits. In hexadecimal, both are exact.
//
// All is computed with integers: the numbers are given by their bits.
include lib.bool
include lib.comparison
include lib.nat
include lib.option
include lib.list
include lib.uint64
include lib.int64
include lib.uint32
include lib.uint8
include lib.uint64_rec
include lib.array
include lib.string
include lib.bignat
include lib.float64
include lib.float32

// Number of bits of the mantissa and of the exponent. The value is m * 2^(e - bias), where [m] has
// the hidden bit.
type format = { mant : uint64 ; expo : uint64 ; bias : int64 }
val format64 : format = { mant = 52u64, expo = 11u64, bias = 1075i64 }
val format32 : format = { mant = 23u64, expo = 8u64, bias = 150i64 }

val to_signed : uint64 ⇒ int64 = primitive uint64_to_int64
val to_unsigned : int64 ⇒ uint64 = primitive int64_to_uint64
val to_char : uint64 ⇒ char = primitive uint64_to_uint8
val of_char64 : char ⇒ uint64 = primitive uint8_to_uint64

type chars = list⟨char⟩

val negate : bool ⇒ bool = fun b { if b { false } else { true } }

//// From a list to a string, and back ////////////////////////////////////////

val rec #loop fill : str ⇒ uint64 ⇒ chars ⇒ str = fun s i l {
  case l {
    []     → s
    c :: l → if inside s i { fill (array_update s i c) (i + 1u64) l } else { s }
  }
}
val rec #loop chars_length : chars ⇒ uint64 ⇒ uint64 = fun l n {
  case l { [] → n | c :: l → chars_length l (n + 1u64) }
}
val of_chars : chars ⇒ str = fun l {
  case l { [] → "" | c :: _ → fill (array_make 0u64 (chars_length l 0u64 - 1u64) c) 0u64 l }
}
val rec #loop chars_from : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ chars ⇒ chars = fun d s i l {
  case d {
    0u64 → l
    p + 1u64 → if inside s i { let l : chars = array_get s i :: l; chars_from p s (i - 1u64) l } else { l }
  }
}
val to_chars : str ⇒ chars = fun s { chars_from (sized (length s)) s (array_max s) [] }

//// Writing //////////////////////////////////////////////////////////////////

val digit : uint64 ⇒ char = fun d { to_char (if d < 10u64 { d + 48u64 } else { d + 87u64 }) }

val rec decimal_from : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ chars ⇒ chars = fun k n l {
  case k {
    0u64 → l
    p + 1u64 →
      let l : chars = digit (n % 10u64) :: l;
      if n < 10u64 { l } else { decimal_from p (n / 10u64) l }
  }
}
// The exponent, with its sign, and a zero before if [two].
val exponent : bool ⇒ int64 ⇒ chars ⇒ chars = fun two e l {
  let neg = e <ᵢ₆₄ 0i64;
  let n = to_unsigned (if neg { 0i64 -ᵢ₆₄ e } else { e });
  let l = decimal_from (sized 20u64) n l;
  let l : chars = if two && n < 10u64 { '0' :: l } else { l };
  (if neg { '-' } else { '+' }) :: l
}

val rec quotient : nat ⇒ bignat ⇒ bignat ⇒ uint64 ⇒ { q : uint64 ; r : bignat } = fun n r s q {
  case n {
    Zero → { q = q, r = r }
    S[n] → case big_compare r s {
      Ls → { q = q, r = r }
      Eq → { q = q + 1u64, r = [] }
      Gr → quotient n (big_sub r s) s (q + 1u64)
    }
  }
}

val below : bool ⇒ cmp ⇒ bool = fun equal c {
  case c { Ls → true | Eq → equal | Gr → false }
}

// The digits of r / s < 1. The distance to the limits of the numbers which are read in the same way
// is low / s and high / s, and the limits are also read in this way if [even].
val rec digits : nat ⇒ bool ⇒ bignat ⇒ bignat ⇒ bignat ⇒ bignat ⇒ list⟨uint64⟩ =
  fun n even r s low high {
    case n {
      Zero → []
      S[n] →
        let low = big_mul_add low 10u64 0u64;
        let high = big_mul_add high 10u64 0u64;
        let d = quotient 9 (big_mul_add r 10u64 0u64) s 0u64;
        let is_low = below even (big_compare d.r low);
        let is_high = below even (big_compare s (big_add d.r high));
        if is_low {
          let up : bool = if is_high {
              case big_compare (big_mul_add d.r 2u64 0u64) s { Ls → false | Eq → true | Gr → true }
            } else { false };
          (if up { d.q + 1u64 } else { d.q }) :: []
        } else { if is_high { d.q + 1u64 :: [] } else { d.q :: digits n even d.r s low high } }
    }
  }

// Multiply [s] by 10 until (r + high) / s is smaller than 1.
val rec scale : nat ⇒ bool ⇒ bignat ⇒ bignat ⇒ bignat ⇒ int64 ⇒ { s : bignat ; k : int64 } =
  fun n even r s high k {
    case n {
      Zero → { s = s, k = k }
      S[n] → if below even (big_compare s (big_add r high)) {
          scale n even r (big_mul_add s 10u64 0u64) high (k +ᵢ₆₄ 1i64)
        } else { { s = s, k = k } }
    }
  }

type decimal = { digits : list⟨uint64⟩ ; k : int64 }

// The shortest digits for m * 2^e, which is 0.d₁d₂… * 10^k. The previous number is closer than the next
// one if [closer].
val shortest : uint64 ⇒ int64 ⇒ bool ⇒ decimal = fun m e closer {
  let even = u64_and m 1u64 =? 0u64;
  let extra = if closer { 2u64 } else { 1u64 };
  let up = if e <ᵢ₆₄ 0i64 { 0u64 } else { to_unsigned e };
  let down = if e <ᵢ₆₄ 0i64 { to_unsigned (0i64 -ᵢ₆₄ e) } else { 0u64 };
  let one = big_of_u64 1u64;
  let r = big_shift (big_of_u64 m) (up + extra);
  let s = big_shift one (down + extra);
  let low = big_shift one up;
  let high = big_shift one (up + extra - 1u64);
  // k is not larger than the right one: log₁₀ 2 is a bit more than 30102 / 100000
  let l = to_unsigned (e +ᵢ₆₄ to_signed (bit_size m) +ᵢ₆₄ 1999i64);
  let k = to_signed (l * 30102u64 / 100000u64) -ᵢ₆₄ 603i64;
  let pos = if k <ᵢ₆₄ 0i64 { 0u64 } else { to_unsigned k };
  let neg = if k <ᵢ₆₄ 0i64 { to_unsigned (0i64 -ᵢ₆₄ k) } else { 0u64 };
  let r = big_mul_pow10 r neg;
  let low = big_mul_pow10 low neg;
  let high = big_mul_pow10 high neg;
  let c = scale 5 even r (big_mul_pow10 s pos) high k;
  { digits = digits 20 even r c.s low high, k = c.k }
}

val rec put_digits : list⟨uint64⟩ ⇒ chars ⇒ chars = fun l r {
  case l { [] → r | d :: l → digit d :: put_digits l r }
}
val rec #loop put_zeros : ∀o, sized64⟨o⟩ ⇒ chars ⇒ chars = fun n l {
  case n { 0u64 → l | p + 1u64 → let l : chars = '0' :: l; put_zeros p l }
}
// The digits before and after the point, where the first part has [n] digits.
val rec put_point : ∀o, sized64⟨o⟩ ⇒ list⟨uint64⟩ ⇒ chars = fun n l {
  case n {
    0u64 →
      let r : chars = case l { [] → '0' :: [] | _ :: _ → put_digits l [] };
      '.' :: r
    p + 1u64 → case l {
      []     → '0' :: put_point p []
      d :: l → digit d :: put_point p l
    }
  }
}

// The point is in the number if its exponent is from -4 to 15.
val put_decimal : decimal ⇒ chars = fun d {
  let k = d.k;
  if 0i64 <ᵢ₆₄ k && k ≤ᵢ₆₄ 16i64 { put_point (sized (to_unsigned k)) d.digits }
  else { if -4i64 <ᵢ₆₄ k && k ≤ᵢ₆₄ 0i64 {
    '0' :: '.' :: put_zeros (sized (to_unsigned (0i64 -ᵢ₆₄ k))) (put_digits d.digits [])
  } else {
    let e : chars = 'e' :: exponent true (k -ᵢ₆₄ 1i64) [];
    case d.digits {
      []     → e
      d :: l →
        let r : chars = case l { [] → e | _ :: _ → '.' :: put_digits l e };
        digit d :: r
    }
  } }
}

// The hexadecimal digits of the [n] highest bits of m, by groups of 4 bits, without the last zeros.
val rec put_hexa : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ chars ⇒ chars = fun n m r {
  case n {
    0u64 → r
    p + 1u64 → if m =? 0u64 { r } else {
      digit (u64_shr m 60u64) :: put_hexa p (u64_shl m 4u64) r }
  }
}

val low_bits : uint64 ⇒ uint64 ⇒ uint64 = fun n x { u64_and x (u64_shl 1u64 n - 1u64) }

val to_text : bool ⇒ format ⇒ uint64 ⇒ str = fun hexa f b {
  let m = low_bits f.mant b;
  let e = low_bits f.expo (u64_shr b f.mant);
  let neg = low_bits 1u64 (u64_shr b (f.mant + f.expo)) =? 1u64;
  let last = u64_shl 1u64 f.expo - 1u64;
  let body : chars =
    if e =? last {
      if m =? 0u64 { 'i' :: 'n' :: 'f' :: [] } else { 'n' :: 'a' :: 'n' :: [] }
    } else {
      let normal = 0u64 < e;
      let e1 = to_signed (if normal { e } else { 1u64 }) -ᵢ₆₄ f.bias;
      let zero : bool = if normal { false } else { m =? 0u64 };
      if hexa {
        let e2 = if zero { 0i64 } else { e1 +ᵢ₆₄ to_signed f.mant };
        let r : chars = 'p' :: exponent false e2 [];
        let r : chars = if m =? 0u64 { r } else {
          '.' :: put_hexa (sized 16u64) (u64_shl m (64u64 - f.mant)) r };
        '0' :: 'x' :: (if normal { '1' } else { '0' }) :: r
      } else {
        if zero { '0' :: '.' :: '0' :: [] } else {
          let full = if normal { m + u64_shl 1u64 f.mant } else { m };
          put_decimal (shortest full e1 (m =? 0u64 && 1u64 < e))
        }
      }
    };
  of_chars (if neg && negate (e =? last && 0u64 < m) { '-' :: body } else { body })
}

//// Reading //////////////////////////////////////////////////////////////////

val rec normal_loop : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ int64 ⇒ { m : uint64 ; e : int64 } = fun d m e {
  case d {
    0u64 → { m = m, e = e }
    p + 1u64 → if u64_shr m 63u64 =? 1u64 { { m = m, e = e } }
      else { normal_loop p (u64_shl m 1u64) (e -ᵢ₆₄ 1i64) }
  }
}

// The bits of the number which is the nearest one of m * 2^e, or of a number a bit larger if [more].
val round : format ⇒ uint64 ⇒ int64 ⇒ bool ⇒ uint64 = fun f m e more {
  if m =? 0u64 { 0u64 } else {
    let n = normal_loop (sized 64u64) m e;
    let drop = 63u64 - f.mant;
    let field = n.e +ᵢ₆₄ to_signed drop +ᵢ₆₄ f.bias;
    let last = u64_shl 1u64 f.expo - 1u64;
    if to_signed last ≤ᵢ₆₄ field { u64_shl last f.mant } else {
      let small = field <ᵢ₆₄ 1i64;
      // the lost bits: all of them, and the result is zero, for the very small numbers
      let drop = if small { drop + to_unsigned (1i64 -ᵢ₆₄ field) } else { drop };
      let field = if small { 1u64 } else { to_unsigned field };
      let q = u64_shr n.m drop;
      let r = n.m - u64_shl q drop;
      let half = u64_shl 1u64 (drop - 1u64);
      let up : bool = if 64u64 < drop { false } else { if half < r { true } else {
          if half =? r { if more { true } else { u64_and q 1u64 =? 1u64 } } else { false } } };
      let q = if up { q + 1u64 } else { q };
      // the hidden bit is added to the exponent
      u64_shl (field - 1u64) f.mant + q
    }
  }
}

type digits = { found : bool ; exp : int64 ; rest : chars }

val value : char ⇒ uint64 = fun c {
  if is_digit c { of_char64 c - 48u64 } else {
    if char_between 'a' 'f' (lowercase c) { of_char64 (lowercase c) - 87u64 } else { 99u64 } }
}

// Decimal digits, with maybe one point: the number is n * 10^exp.
val rec #loop read_digits : chars ⇒ bool ⇒ bool ⇒ int64 ⇒ bignat
    ⇒ { n : bignat ; d : digits } = fun l point found e n {
  case l {
    []      → { n = n, d = { found = found, exp = e, rest = [] } }
    c :: l1 →
      if value c < 10u64 {
        read_digits l1 point true (if point { e -ᵢ₆₄ 1i64 } else { e }) (big_mul_add n 10u64 (value c))
      } else { if c =?₈ '.' && negate point { read_digits l1 true found e n }
      else { { n = n, d = { found = found, exp = e, rest = l } } } }
  }
}

// The same in hexadecimal, for n * 2^exp: what is after the first 60 bits is only in [more].
val rec #loop read_hexa : chars ⇒ bool ⇒ bool ⇒ int64 ⇒ uint64 ⇒ bool
    ⇒ { n : uint64 ; more : bool ; d : digits } = fun l point found e n more {
  case l {
    []      → { n = n, more = more, d = { found = found, exp = e, rest = [] } }
    c :: l1 →
      if value c < 16u64 {
        let full = 0u64 < u64_shr n 56u64;
        let n1 = if full { n } else { n * 16u64 + value c };
        let more1 : bool = if full { if value c =? 0u64 { more } else { true } } else { more };
        let e1 = e +ᵢ₆₄ (if full { 4i64 } else { 0i64 }) -ᵢ₆₄ (if point { 4i64 } else { 0i64 });
        read_hexa l1 point true e1 n1 more1
      } else { if c =?₈ '.' && negate point { read_hexa l1 true found e n more }
      else { { n = n, more = more, d = { found = found, exp = e, rest = l } } } }
  }
}

val rec #loop read_int : chars ⇒ bool ⇒ int64 ⇒ option⟨int64⟩ = fun l found n {
  case l {
    []     → if found { Some[n] } else { None }
    c :: l → if value c < 10u64 {
        // larger exponents give the same result
        read_int l true (if n <ᵢ₆₄ 1000000000i64 { n *ᵢ₆₄ 10i64 +ᵢ₆₄ to_signed (value c) } else { n })
      } else { None }
  }
}
// The end of the number: nothing, or an exponent.
val read_exponent : char ⇒ chars ⇒ option⟨int64⟩ = fun mark l {
  case l {
    []     → Some[0i64]
    c :: l → if lowercase c =?₈ mark {
        case l {
          []      → None
          c :: l1 →
            if c =?₈ '-' {
              case read_int l1 false 0i64 { None → None | Some[n] → Some[0i64 -ᵢ₆₄ n] }
            } else { if c =?₈ '+' { read_int l1 false 0i64 } else { read_int l false 0i64 } }
        }
      } else { None }
  }
}

// The first bits of a / b < 2, and what remains.
val rec divide : ∀o, sized64⟨o⟩ ⇒ bignat ⇒ bignat ⇒ uint64 ⇒ { q : uint64 ; more : bool } = fun d a b q {
  case d {
    0u64 → { q = q, more = negate (big_is_zero a) }
    p + 1u64 →
      let less : bool = case big_compare a b { Ls → true | Eq → false | Gr → false };
      let a = if less { a } else { big_sub a b };
      divide p (big_mul_add a 2u64 0u64) b (if less { q * 2u64 } else { q * 2u64 + 1u64 })
  }
}

// The bits of n * 10^e.
val of_decimal : format ⇒ bignat ⇒ int64 ⇒ uint64 = fun f n e {
  let size = to_signed (big_size n);
  if size =?ᵢ₆₄ 0i64 { 0u64 } else {
    if 400i64 <ᵢ₆₄ e { u64_shl (u64_shl 1u64 f.expo - 1u64) f.mant } else {
      // the number is smaller than 10^(e + size)
      if e +ᵢ₆₄ size <ᵢ₆₄ -400i64 { 0u64 } else {
        let neg = e <ᵢ₆₄ 0i64;
        let a = if neg { n } else { big_mul_pow10 n (to_unsigned e) };
        let b = if neg { big_mul_pow10 (big_of_u64 1u64) (to_unsigned (0i64 -ᵢ₆₄ e)) }
                else { big_of_u64 1u64 };
        let d = to_signed (big_size a) -ᵢ₆₄ to_signed (big_size b);
        let a = if d <ᵢ₆₄ 0i64 { big_shift a (to_unsigned (0i64 -ᵢ₆₄ d)) } else { a };
        let b = if d <ᵢ₆₄ 0i64 { b } else { big_shift b (to_unsigned d) };
        let q = divide (sized 64u64) a b 0u64;
        round f q.q (d -ᵢ₆₄ 63i64) q.more
      }
    }
  }
}

val rec is_prefix : chars ⇒ chars ⇒ bool = fun l r {
  case l {
    []     → case r { [] → true | _ :: _ → false }
    c :: l → case r { [] → false | d :: r → if lowercase d =?₈ c { is_prefix l r } else { false } }
  }
}

val read_decimal : format ⇒ chars ⇒ option⟨uint64⟩ = fun f l {
  let r = read_digits l false false 0i64 [];
  if r.d.found {
    case read_exponent 'e' r.d.rest { None → None | Some[e] → Some[of_decimal f r.n (r.d.exp +ᵢ₆₄ e)] }
  } else { None }
}
val read_hexadecimal : format ⇒ chars ⇒ option⟨uint64⟩ = fun f l {
  let r = read_hexa l false false 0i64 0u64 false;
  if r.d.found {
    case read_exponent 'p' r.d.rest {
      None → None | Some[e] → Some[round f r.n (r.d.exp +ᵢ₆₄ e) r.more] }
  } else { None }
}

val read_unsigned : format ⇒ chars ⇒ option⟨uint64⟩ = fun f l {
  let inf = u64_shl (u64_shl 1u64 f.expo - 1u64) f.mant;
  if is_prefix ('i' :: 'n' :: 'f' :: []) l { Some[inf] } else {
    if is_prefix ('n' :: 'a' :: 'n' :: []) l { Some[inf + 1u64] } else {
      case l {
        []     → None
        a :: m → case m {
          []     → read_decimal f l
          b :: r → if a =?₈ '0' && lowercase b =?₈ 'x' { read_hexadecimal f r } else { read_decimal f l }
        }
      }
    }
  }
}

// [None] if this is not a number.
val of_text : format ⇒ str ⇒ option⟨uint64⟩ = fun f s {
  case to_chars s {
    []     → None
    c :: l → if c =?₈ '-' {
        case read_unsigned f l {
          None → None | Some[b] → Some[b + u64_shl 1u64 (f.mant + f.expo)] }
      } else { if c =?₈ '+' { read_unsigned f l } else { read_unsigned f (c :: l) } }
  }
}

//// For the two types ////////////////////////////////////////////////////////

val f64_to_string : float64 ⇒ str = fun x { to_text false format64 (f64_to_bits x) }
val f64_to_hexa   : float64 ⇒ str = fun x { to_text true format64 (f64_to_bits x) }
// In decimal or in hexadecimal.
val f64_of_string : str ⇒ option⟨float64⟩ = fun s {
  case of_text format64 s { None → None | Some[b] → Some[f64_of_bits b] } }

val u32_to_bits64 : uint32 ⇒ uint64 = primitive uint32_to_uint64
val bits64_to_u32 : uint64 ⇒ uint32 = primitive uint64_to_uint32
val f32_to_string : float32 ⇒ str = fun x { to_text false format32 (u32_to_bits64 (f32_to_bits x)) }
val f32_to_hexa   : float32 ⇒ str = fun x { to_text true format32 (u32_to_bits64 (f32_to_bits x)) }
val f32_of_string : str ⇒ option⟨float32⟩ = fun s {
  case of_text format32 s { None → None | Some[b] → Some[f32_of_bits (bits64_to_u32 b)] } }

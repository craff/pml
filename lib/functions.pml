// The usual functions on the numbers of 64 bits, without the library of C: the results are the same on all the machines. They are not proved;
// the relative error is a few units of the last place, and the angles must stay below 10^6.
include lib.bool
include lib.list
include lib.int64
include lib.uint64
include lib.float64

val pi : float64 = 3.141592653589793f64
// c1 + x (c2 + x (c3 + …))
val rec series : list⟨float64⟩ ⇒ float64 ⇒ float64 = fun l x { case l { [] → 0.0f64 | c :: l → c +ᶠ x *ᶠ series l x } }

// Of an angle between -π/4 and π/4.
val small_sin : float64 ⇒ float64 = fun x {
  x *ᶠ series (1.0f64 :: -0.16666666666666666f64 :: 0.008333333333333333f64 :: -0.0001984126984126984f64 :: 0.0000027557319223985893f64
    :: -0.000000025052108385441720f64 :: 0.00000000016059043836821613f64 :: -0.00000000000076471637318198164f64 :: []) (x *ᶠ x) }
val small_cos : float64 ⇒ float64 = fun x {
  series (1.0f64 :: -0.5f64 :: 0.041666666666666664f64 :: -0.001388888888888889f64 :: 0.0000248015873015873f64 :: -0.00000027557319223985888f64
    :: 0.0000000020876756987868100f64 :: -0.000000000011470745597729725f64 :: 0.000000000000047794773323873853f64 :: []) (x *ᶠ x) }
// The number of quarters of a turn, and what remains. π/2 is the sum of two numbers, and the first one has zeros at its end.
type angle = { quarter : uint64 ; rest : float64 }
val reduce : float64 ⇒ angle = fun x {
  let k = f64_to_i64 (x *ᶠ 0.6366197723675814f64 +ᶠ (if 0.0f64 ≤ᶠ x { 0.5f64 } else { -0.5f64 })); let n = f64_of_i64 k;
  { quarter = i64_to_u64 k % 4u64, rest = (x -ᶠ n *ᶠ 1.5707963267341256f64) -ᶠ n *ᶠ 0.00000000006077100506506192f64 } }
val sin : float64 ⇒ float64 = fun x {
  let a = reduce x; let y = a.rest; let q = a.quarter;
  if q =? 0u64 { small_sin y } else { if q =? 1u64 { small_cos y } else { if q =? 2u64 { -0.0f64 -ᶠ small_sin y } else { -0.0f64 -ᶠ small_cos y } } } }
val cos : float64 ⇒ float64 = fun x {
  let a = reduce x; let y = a.rest; let q = a.quarter;
  if q =? 0u64 { small_cos y } else { if q =? 1u64 { -0.0f64 -ᶠ small_sin y } else { if q =? 2u64 { -0.0f64 -ᶠ small_cos y } else { small_sin y } } } }
val tan : float64 ⇒ float64 = fun x { sin x /ᶠ cos x }

// The angle is cut in two, twice: then the series is fast.
val atan : float64 ⇒ float64 = fun x {
  let half = fun x { x /ᶠ (1.0f64 +ᶠ f64_sqrt (1.0f64 +ᶠ x *ᶠ x)) }; let large = 1.0f64 <ᶠ x *ᶠ x;
  let y = half (half (if large { 1.0f64 /ᶠ x } else { x }));
  let r = 4.0f64 *ᶠ y *ᶠ series (1.0f64 :: -0.3333333333333333f64 :: 0.2f64 :: -0.14285714285714285f64 :: 0.1111111111111111f64 :: -0.09090909090909091f64
    :: 0.07692307692307693f64 :: -0.06666666666666667f64 :: 0.058823529411764705f64 :: -0.05263157894736842f64 :: 0.047619047619047616f64 :: []) (y *ᶠ y);
  if large { (if 0.0f64 <ᶠ x { 1.5707963267948966f64 } else { -1.5707963267948966f64 }) -ᶠ r } else { r } }
val asin : float64 ⇒ float64 = fun x { 2.0f64 *ᶠ atan (x /ᶠ (1.0f64 +ᶠ f64_sqrt ((1.0f64 -ᶠ x) *ᶠ (1.0f64 +ᶠ x)))) }
val acos : float64 ⇒ float64 = fun x { 2.0f64 *ᶠ atan (f64_sqrt ((1.0f64 -ᶠ x) /ᶠ (1.0f64 +ᶠ x))) }

// 2^k for k from -1022 to 1023.
val power_of_2 : int64 ⇒ float64 = fun k { f64_of_bits (u64_shl (i64_to_u64 k + 1023u64) 52u64) }
val exp : float64 ⇒ float64 = fun x {
  if x <ᶠ -745.0f64 { 0.0f64 } else { if 709.7827128933841f64 <ᶠ x { f64_infinity } else {
    let k = f64_to_i64 (x *ᶠ 1.4426950408889634f64 +ᶠ (if 0.0f64 ≤ᶠ x { 0.5f64 } else { -0.5f64 })); let n = f64_of_i64 k;
    let y = (x -ᶠ n *ᶠ 0.6931471803691238f64) -ᶠ n *ᶠ 0.00000000019082149292705877f64;
    let e = series (1.0f64 :: 1.0f64 :: 0.5f64 :: 0.16666666666666666f64 :: 0.041666666666666664f64 :: 0.008333333333333333f64 :: 0.001388888888888889f64
      :: 0.0001984126984126984f64 :: 0.0000248015873015873f64 :: 0.0000027557319223985893f64 :: 0.00000027557319223985888f64 :: 0.000000025052108385441720f64
      :: 0.0000000020876756987868100f64 :: 0.00000000016059043836821613f64 :: []) y;
    // in two times: the number may be very small
    let h = k /ᵢ₆₄ 2i64; e *ᶠ power_of_2 h *ᶠ power_of_2 (k -ᵢ₆₄ h) } } }
// x = m 2^k with m between 0.7 and 1.5.
val log : float64 ⇒ float64 = fun x {
  if x ≤ᶠ 0.0f64 { if x =?ᶠ 0.0f64 { -1.0f64 /ᶠ 0.0f64 } else { f64_nan } } else { if f64_infinity ≤ᶠ x { x } else {
    let small = x <ᶠ 0.00000000000000000001f64; let y = if small { x *ᶠ 18446744073709551616.0f64 *ᶠ 18446744073709551616.0f64 } else { x };
    let n = f64_to_bits y; let e = u64_shr n 52u64; let m = f64_of_bits (n % 4503599627370496u64 + 4607182418800017408u64);
    let big = 1.4142135623730951f64 <ᶠ m; let m = if big { 0.5f64 *ᶠ m } else { m };
    let k = f64_of_i64 (i64_of_u64 (e + (if big { 1u64 } else { 0u64 }) - 1023u64 - (if small { 128u64 } else { 0u64 })));
    let s = (m -ᶠ 1.0f64) /ᶠ (m +ᶠ 1.0f64);
    let r = 2.0f64 *ᶠ s *ᶠ series (1.0f64 :: 0.3333333333333333f64 :: 0.2f64 :: 0.14285714285714285f64 :: 0.1111111111111111f64 :: 0.09090909090909091f64 :: 0.07692307692307693f64
      :: 0.06666666666666667f64 :: 0.058823529411764705f64 :: 0.05263157894736842f64 :: 0.047619047619047616f64 :: []) (s *ᶠ s);
    k *ᶠ 0.6931471803691238f64 +ᶠ (r +ᶠ k *ᶠ 0.00000000019082149292705877f64) } } }

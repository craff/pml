// The types of indexes of arrays, with one interface: the proofs about algorithms on arrays
// are done once. The function [code] keeps the order, and is only for the proofs.
include lib.bool
include lib.comparison
include lib.nat
include lib.nat_proofs
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.array
include lib.uint8
include lib.uint16
include lib.uint32
include lib.int64
include lib.int8
include lib.int16
include lib.int32

// The indexes from [lo] to [hi].
type range⟨ix:τ,i:ο,lo:τ,hi:τ⟩ = ∃k, k∈((i | ix.leq lo k) | ix.leq k hi)

type indexes⟨i⟩ = ∃o:ι, o∈
  { code  : i ⇒ uint64
  ; leq   : i ⇒ i ⇒ bool
  ; dist  : i ⇒ i ⇒ uint64  // from the first one to the second one
  ; shift : i ⇒ uint64 ⇒ i  // add a distance
  ; inj   : ∀x y∈i, o.code x ≡ o.code y ⇒ x ≡ y
  ; order : ∀x y∈i, o.leq x y ≡ (o.code x ≤ o.code y)
  ; diff  : ∀x y∈i, o.code x ≤ o.code y ⇒ o.dist x y ≡ o.code y - o.code x
  ; move  : ∀x y∈i, ∀d∈uint64, o.code x ≤ o.code y ⇒ d ≤ o.code y - o.code x ⇒
              o.code (o.shift x d) ≡ o.code x + d
  // the bounds of an array, or of a part of an array
  ; bounds : ∀a, ∀t∈part⟨i,a⟩, ∀k∈i, inside t k ≡ (o.leq (array_min t) k && o.leq k (array_max t))
  // creation of an array
  ; init  : ∀a, ∀lo hi∈i, (range⟨o,i,lo,hi⟩ ⇒ a) ⇒ array⟨i,a⟩
  ; inside_init : ∀a, ∀lo hi∈i, ∀f∈(range⟨o,i,lo,hi⟩ ⇒ a), ∀k∈i,
              inside (o.init lo hi f) k ≡ (o.leq lo k && o.leq k hi)
  ; get_init : ∀a, ∀lo hi∈i, ∀f∈(range⟨o,i,lo,hi⟩ ⇒ a), ∀k∈range⟨o,i,lo,hi⟩,
              array_get (o.init lo hi f) k ≡ f k
  // array that is filled later: see lib/array_fill.pml
  ; new   : ∀a, array⟨i,a⟩ ⇒ i ⇒ i ⇒ array⟨i,any⟩
  ; inside_new : ∀a, ∀t∈array⟨i,a⟩, ∀lo hi k∈i, inside (o.new t lo hi) k ≡ (o.leq lo k && o.leq k hi)
  // parts of an array, before the index [m] and from it: see lib/array_part.pml
  ; inside_left  : ∀a, ∀t∈part⟨i,a⟩, ∀m k∈i,
              inside (primitive part_left t m) k ≡ (inside t k && not (o.leq m k))
  ; inside_right : ∀a, ∀t∈part⟨i,a⟩, ∀m k∈i,
              inside (primitive part_right t m) k ≡ (inside t k && o.leq m k)
  ; meets : ∀a, ∀t u∈part⟨i,a⟩, ¬ o.leq (array_min u) (array_max t) ⇒
              array_min u ≡ o.shift (array_max t) 1u64 ⇒ primitive part_meets t u
  // the smallest and the greatest indexes
  ; first : i
  ; last  : i
  ; several : ¬ o.leq o.last o.first
  ; top   : ∀x∈i, o.leq x o.last
  ; ⋯ }

//// The greatest index of each type /////////////////////////////////////////

val top_u64 : ∀x∈uint64, x ≤ 18446744073709551615u64 = fun x {
  let m = 18446744073709551615u64;
  if x ≤ m { qed } else {
    use lt_nat m 0u64; use to_nat_zero; use not_leq_lt m x {}; use next_index m x {}; ✂ } }
val next_lt : ∀x y∈uint64, x < y + 1u64 ⇒ y < y + 1u64 ⇒ x ≤ y =
  fun x y h1 h2 {
    if x ≤ y { qed } else { let z = y + 1u64;
      use lt_not_leq64 x z {}; use next_leq y x {} {}; ✂ } }
val top_u8 : ∀x∈uint8, x ≤₈ 255u8 = fun x {
  use u8_max x; use next_lt (u8_to_u64 x) 255u64 {} {}; use u8_leq_law x 255u8; qed }
val top_u16 : ∀x∈uint16, x ≤₁₆ 65535u16 = fun x {
  use u16_max x; use next_lt (u16_to_u64 x) 65535u64 {} {}; use u16_leq_law x 65535u16; qed }
val top_u32 : ∀x∈uint32, x ≤₃₂ 4294967295u32 = fun x {
  use u32_max x; use next_lt (u32_to_u64 x) 4294967295u64 {} {}; use u32_leq_law x 4294967295u32; qed }
val top_i64 : ∀x∈int64, x ≤ᵢ₆₄ 9223372036854775807i64 = fun x {
  use i64_leq_law x 9223372036854775807i64; use top_u64 (i64_to_u64 x + 9223372036854775808u64); qed }
val top_i8 : ∀x∈int8, x ≤ᵢ₈ 127i8 = fun x { use i8_max x; use i8_leq_law x 127i8; qed }
val top_i16 : ∀x∈int16, x ≤ᵢ₁₆ 32767i16 = fun x { use i16_max x; use i16_leq_law x 32767i16; qed }
val top_i32 : ∀x∈int32, x ≤ᵢ₃₂ 2147483647i32 = fun x { use i32_max x; use i32_leq_law x 2147483647i32; qed }

val index_u64 : indexes⟨uint64⟩ =
  { code  = fun x { x }
  , leq   = fun x y { x ≤ y }
  , dist  = fun x y { y - x }
  , shift = fun x d { x + d }
  , inj   = fun x y h { h }
  , order = fun x y { qed }
  , diff  = fun x y h { qed }
  , move  = fun x y d h1 h2 { qed }
  , bounds = fun t k { axiom }
  , init  = primitive uint64_array_init
  , inside_init = fun lo hi f k { axiom }
  , get_init = fun lo hi f k { axiom }
  , new   = primitive uint64_array_new
  , inside_new = fun t lo hi k { axiom }
  , inside_left  = fun t m k { axiom }
  , inside_right = fun t m k { axiom }
  , meets = fun t u h1 h2 { axiom }
  , first = 0u64
  , last  = 18446744073709551615u64
  , several = qed
  , top   = fun x { top_u64 x } }

//// Smaller types ///////////////////////////////////////////////////////////

val index_u8 : indexes⟨uint8⟩ =
  { code  = fun x { u8_to_u64 x }
  , leq   = fun x y { x ≤₈ y }
  , dist  = fun x y { u8_to_u64 y - u8_to_u64 x }
  , shift = fun x d { u8_of_u64 (u8_to_u64 x + d) }
  , inj   = fun x y h { use u8_of_to x; use u8_of_to y; qed }
  , order = fun x y { use u8_leq_law x y; qed }
  , diff  = fun x y h { qed }
  , move  = fun x y d h1 h2 { 
      let a = u8_to_u64 x; let b = u8_to_u64 y;
      use shift_leq a b d {} {}; use u8_max y; use leq_lt_trans64 (a + d) b 256u64 {} {};
      use u8_to_of (a + d); use mod_small (a + d) 256u64 {}; qed }
  , bounds = fun t k { axiom }
  , init  = primitive uint8_array_init
  , inside_init = fun lo hi f k { axiom }
  , get_init = fun lo hi f k { axiom }
  , new   = primitive uint8_array_new
  , inside_new = fun t lo hi k { axiom }
  , inside_left  = fun t m k { axiom }
  , inside_right = fun t m k { axiom }
  , meets = fun t u h1 h2 { axiom }
  , first = 0u8
  , last  = 255u8
  , several = qed
  , top   = fun x { top_u8 x } }

val index_u16 : indexes⟨uint16⟩ =
  { code  = fun x { u16_to_u64 x }
  , leq   = fun x y { x ≤₁₆ y }
  , dist  = fun x y { u16_to_u64 y - u16_to_u64 x }
  , shift = fun x d { u16_of_u64 (u16_to_u64 x + d) }
  , inj   = fun x y h { use u16_of_to x; use u16_of_to y; qed }
  , order = fun x y { use u16_leq_law x y; qed }
  , diff  = fun x y h { qed }
  , move  = fun x y d h1 h2 { 
      let a = u16_to_u64 x; let b = u16_to_u64 y;
      use shift_leq a b d {} {}; use u16_max y; use leq_lt_trans64 (a + d) b 65536u64 {} {};
      use u16_to_of (a + d); use mod_small (a + d) 65536u64 {}; qed }
  , bounds = fun t k { axiom }
  , init  = primitive uint16_array_init
  , inside_init = fun lo hi f k { axiom }
  , get_init = fun lo hi f k { axiom }
  , new   = primitive uint16_array_new
  , inside_new = fun t lo hi k { axiom }
  , inside_left  = fun t m k { axiom }
  , inside_right = fun t m k { axiom }
  , meets = fun t u h1 h2 { axiom }
  , first = 0u16
  , last  = 65535u16
  , several = qed
  , top   = fun x { top_u16 x } }

val index_u32 : indexes⟨uint32⟩ =
  { code  = fun x { u32_to_u64 x }
  , leq   = fun x y { x ≤₃₂ y }
  , dist  = fun x y { u32_to_u64 y - u32_to_u64 x }
  , shift = fun x d { u32_of_u64 (u32_to_u64 x + d) }
  , inj   = fun x y h { use u32_of_to x; use u32_of_to y; qed }
  , order = fun x y { use u32_leq_law x y; qed }
  , diff  = fun x y h { qed }
  , move  = fun x y d h1 h2 { 
      let a = u32_to_u64 x; let b = u32_to_u64 y;
      use shift_leq a b d {} {}; use u32_max y; use leq_lt_trans64 (a + d) b 4294967296u64 {} {};
      use u32_to_of (a + d); use mod_small (a + d) 4294967296u64 {}; qed }
  , bounds = fun t k { axiom }
  , init  = primitive uint32_array_init
  , inside_init = fun lo hi f k { axiom }
  , get_init = fun lo hi f k { axiom }
  , new   = primitive uint32_array_new
  , inside_new = fun t lo hi k { axiom }
  , inside_left  = fun t m k { axiom }
  , inside_right = fun t m k { axiom }
  , meets = fun t u h1 h2 { axiom }
  , first = 0u32
  , last  = 4294967295u32
  , several = qed
  , top   = fun x { top_u32 x } }

//// Signed types ////////////////////////////////////////////////////////////

def half64 = 9223372036854775808u64

// Exchange [half64] and the distance.
val add_half : ∀a d∈uint64, (a + d) + half64 ≡ (a + half64) + d =
  fun a d {
    use add_assoc a d half64; use add_comm d half64; use add_assoc a half64 d; qed }
val sub_half : ∀a b∈uint64, (b + half64) - (a + half64) ≡ b - a =
  fun a b {
    use add_comm a half64; use add_comm b half64;
    use add_sub_assoc half64 a b; use add_comm (half64 + a) (b - a);
    use add_sub (b - a) (half64 + a); qed }

val index_i64 : indexes⟨int64⟩ =
  { code  = fun x { i64_to_u64 x + half64 }
  , leq   = fun x y { x ≤ᵢ₆₄ y }
  , dist  = fun x y { i64_to_u64 y - i64_to_u64 x }
  , shift = fun x d { i64_of_u64 (i64_to_u64 x + d) }
  , inj   = fun x y h { 
      use add_sub (i64_to_u64 x) half64; use add_sub (i64_to_u64 y) half64;
      use i64_of_to x; use i64_of_to y; qed }
  , order = fun x y { use i64_leq_law x y; qed }
  , diff  = fun x y h { use sub_half (i64_to_u64 x) (i64_to_u64 y); qed }
  , move  = fun x y d h1 h2 { let a = i64_to_u64 x; use i64_to_of (a + d); use add_half a d; qed }
  , bounds = fun t k { axiom }
  , init  = primitive int64_array_init
  , inside_init = fun lo hi f k { axiom }
  , get_init = fun lo hi f k { axiom }
  , new   = primitive int64_array_new
  , inside_new = fun t lo hi k { axiom }
  , inside_left  = fun t m k { axiom }
  , inside_right = fun t m k { axiom }
  , meets = fun t u h1 h2 { axiom }
  , first = -9223372036854775808i64
  , last  = 9223372036854775807i64
  , several = qed
  , top   = fun x { top_i64 x } }

val shift_i64 : ∀x y∈int64, ∀d∈uint64,
    i64_to_u64 x + half64 ≤ i64_to_u64 y + half64 ⇒
    d ≤ (i64_to_u64 y + half64) - (i64_to_u64 x + half64) ⇒
    ∀lo hi∈int64, lo ≤ᵢ₆₄ x ⇒ y ≤ᵢ₆₄ hi ⇒
    (lo ≤ᵢ₆₄ i64_of_u64 (i64_to_u64 x + d) && i64_of_u64 (i64_to_u64 x + d) ≤ᵢ₆₄ hi) =
  fun x y d h1 h2 lo hi h3 h4 {
    let u = i64_to_u64 x + d; let z = i64_of_u64 u;
    let l = i64_to_u64 lo + half64; let a = i64_to_u64 x + half64;
    let b = i64_to_u64 y + half64; let h = i64_to_u64 hi + half64;
    use i64_to_of u; use add_half (i64_to_u64 x) d; use shift_leq a b d {} {};
    use i64_leq_law lo x; use i64_leq_law y hi; use i64_leq_law lo z; use i64_leq_law z hi;
    use leq_trans64 l a (a + d) {} {}; use leq_trans64 (a + d) b h {} {}; qed
  }

val inj_i64 : ∀x y∈int64, i64_to_u64 x + half64 ≡ i64_to_u64 y + half64 ⇒ x ≡ y =
  fun x y h {
    use add_sub (i64_to_u64 x) half64; use add_sub (i64_to_u64 y) half64;
    use i64_of_to x; use i64_of_to y; qed }

val inj_i8 : ∀x y∈int8,
    i64_to_u64 (i8_to_i64 x) + half64 ≡ i64_to_u64 (i8_to_i64 y) + half64 ⇒ x ≡ y =
  fun x y h {
    use inj_i64 (i8_to_i64 x) (i8_to_i64 y) {}; use i8_of_to x; use i8_of_to y; qed }
val move_i8 : ∀x y∈int8, ∀d∈uint64,
    i64_to_u64 (i8_to_i64 x) + half64 ≤ i64_to_u64 (i8_to_i64 y) + half64 ⇒
    d ≤ (i64_to_u64 (i8_to_i64 y) + half64) - (i64_to_u64 (i8_to_i64 x) + half64) ⇒
    i64_to_u64 (i8_to_i64 (i8_of_i64 (i64_of_u64 (i64_to_u64 (i8_to_i64 x) + d)))) + half64
      ≡ (i64_to_u64 (i8_to_i64 x) + half64) + d =
  fun x y d h1 h2 {
    let x' = i8_to_i64 x; let y' = i8_to_i64 y;
    use i8_min x; use i8_max y;
    use shift_i64 x' y' d {} {} -128i64 127i64 {} {};
    let z = i64_of_u64 (i64_to_u64 x' + d);
    use i8_to_of z {} {};
    use i64_to_of (i64_to_u64 x' + d); use add_half (i64_to_u64 x') d; qed }
val inj_i16 : ∀x y∈int16,
    i64_to_u64 (i16_to_i64 x) + half64 ≡ i64_to_u64 (i16_to_i64 y) + half64 ⇒ x ≡ y =
  fun x y h {
    use inj_i64 (i16_to_i64 x) (i16_to_i64 y) {}; use i16_of_to x; use i16_of_to y; qed }
val move_i16 : ∀x y∈int16, ∀d∈uint64,
    i64_to_u64 (i16_to_i64 x) + half64 ≤ i64_to_u64 (i16_to_i64 y) + half64 ⇒
    d ≤ (i64_to_u64 (i16_to_i64 y) + half64) - (i64_to_u64 (i16_to_i64 x) + half64) ⇒
    i64_to_u64 (i16_to_i64 (i16_of_i64 (i64_of_u64 (i64_to_u64 (i16_to_i64 x) + d)))) + half64
      ≡ (i64_to_u64 (i16_to_i64 x) + half64) + d =
  fun x y d h1 h2 {
    let x' = i16_to_i64 x; let y' = i16_to_i64 y;
    use i16_min x; use i16_max y;
    use shift_i64 x' y' d {} {} -32768i64 32767i64 {} {};
    let z = i64_of_u64 (i64_to_u64 x' + d);
    use i16_to_of z {} {};
    use i64_to_of (i64_to_u64 x' + d); use add_half (i64_to_u64 x') d; qed }
val inj_i32 : ∀x y∈int32,
    i64_to_u64 (i32_to_i64 x) + half64 ≡ i64_to_u64 (i32_to_i64 y) + half64 ⇒ x ≡ y =
  fun x y h {
    use inj_i64 (i32_to_i64 x) (i32_to_i64 y) {}; use i32_of_to x; use i32_of_to y; qed }
val move_i32 : ∀x y∈int32, ∀d∈uint64,
    i64_to_u64 (i32_to_i64 x) + half64 ≤ i64_to_u64 (i32_to_i64 y) + half64 ⇒
    d ≤ (i64_to_u64 (i32_to_i64 y) + half64) - (i64_to_u64 (i32_to_i64 x) + half64) ⇒
    i64_to_u64 (i32_to_i64 (i32_of_i64 (i64_of_u64 (i64_to_u64 (i32_to_i64 x) + d)))) + half64
      ≡ (i64_to_u64 (i32_to_i64 x) + half64) + d =
  fun x y d h1 h2 {
    let x' = i32_to_i64 x; let y' = i32_to_i64 y;
    use i32_min x; use i32_max y;
    use shift_i64 x' y' d {} {} -2147483648i64 2147483647i64 {} {};
    let z = i64_of_u64 (i64_to_u64 x' + d);
    use i32_to_of z {} {};
    use i64_to_of (i64_to_u64 x' + d); use add_half (i64_to_u64 x') d; qed }

val index_i8 : indexes⟨int8⟩ =
  { code  = fun x { i64_to_u64 (i8_to_i64 x) + half64 }
  , leq   = fun x y { x ≤ᵢ₈ y }
  , dist  = fun x y { i64_to_u64 (i8_to_i64 y) - i64_to_u64 (i8_to_i64 x) }
  , shift = fun x d { i8_of_i64 (i64_of_u64 (i64_to_u64 (i8_to_i64 x) + d)) }
  , inj   = fun x y h { inj_i8 x y {} }
  , order = fun x y { use i8_leq_law x y; use i64_leq_law (i8_to_i64 x) (i8_to_i64 y); qed }
  , diff  = fun x y h { use sub_half (i64_to_u64 (i8_to_i64 x)) (i64_to_u64 (i8_to_i64 y)); qed }
  , move  = fun x y d h1 h2 { move_i8 x y d {} {} }
  , bounds = fun t k { axiom }
  , init  = primitive int8_array_init
  , inside_init = fun lo hi f k { axiom }
  , get_init = fun lo hi f k { axiom }
  , new   = primitive int8_array_new
  , inside_new = fun t lo hi k { axiom }
  , inside_left  = fun t m k { axiom }
  , inside_right = fun t m k { axiom }
  , meets = fun t u h1 h2 { axiom }
  , first = -128i8
  , last  = 127i8
  , several = qed
  , top   = fun x { top_i8 x } }

val index_i16 : indexes⟨int16⟩ =
  { code  = fun x { i64_to_u64 (i16_to_i64 x) + half64 }
  , leq   = fun x y { x ≤ᵢ₁₆ y }
  , dist  = fun x y { i64_to_u64 (i16_to_i64 y) - i64_to_u64 (i16_to_i64 x) }
  , shift = fun x d { i16_of_i64 (i64_of_u64 (i64_to_u64 (i16_to_i64 x) + d)) }
  , inj   = fun x y h { inj_i16 x y {} }
  , order = fun x y { use i16_leq_law x y; use i64_leq_law (i16_to_i64 x) (i16_to_i64 y); qed }
  , diff  = fun x y h { use sub_half (i64_to_u64 (i16_to_i64 x)) (i64_to_u64 (i16_to_i64 y)); qed }
  , move  = fun x y d h1 h2 { move_i16 x y d {} {} }
  , bounds = fun t k { axiom }
  , init  = primitive int16_array_init
  , inside_init = fun lo hi f k { axiom }
  , get_init = fun lo hi f k { axiom }
  , new   = primitive int16_array_new
  , inside_new = fun t lo hi k { axiom }
  , inside_left  = fun t m k { axiom }
  , inside_right = fun t m k { axiom }
  , meets = fun t u h1 h2 { axiom }
  , first = -32768i16
  , last  = 32767i16
  , several = qed
  , top   = fun x { top_i16 x } }

val index_i32 : indexes⟨int32⟩ =
  { code  = fun x { i64_to_u64 (i32_to_i64 x) + half64 }
  , leq   = fun x y { x ≤ᵢ₃₂ y }
  , dist  = fun x y { i64_to_u64 (i32_to_i64 y) - i64_to_u64 (i32_to_i64 x) }
  , shift = fun x d { i32_of_i64 (i64_of_u64 (i64_to_u64 (i32_to_i64 x) + d)) }
  , inj   = fun x y h { inj_i32 x y {} }
  , order = fun x y { use i32_leq_law x y; use i64_leq_law (i32_to_i64 x) (i32_to_i64 y); qed }
  , diff  = fun x y h { use sub_half (i64_to_u64 (i32_to_i64 x)) (i64_to_u64 (i32_to_i64 y)); qed }
  , move  = fun x y d h1 h2 { move_i32 x y d {} {} }
  , bounds = fun t k { axiom }
  , init  = primitive int32_array_init
  , inside_init = fun lo hi f k { axiom }
  , get_init = fun lo hi f k { axiom }
  , new   = primitive int32_array_new
  , inside_new = fun t lo hi k { axiom }
  , inside_left  = fun t m k { axiom }
  , inside_right = fun t m k { axiom }
  , meets = fun t u h1 h2 { axiom }
  , first = -2147483648i32
  , last  = 2147483647i32
  , several = qed
  , top   = fun x { top_i32 x } }

//// Lemmas for all the types ////////////////////////////////////////////////

val index_refl : ∀i, ∀o∈indexes⟨i⟩, ∀x∈i, o.leq x x =
  fun o x { use o.order x x; use leq_refl64 (o.code x); qed }

val index_trans : ∀i, ∀o∈indexes⟨i⟩, ∀x y z∈i, o.leq x y ⇒ o.leq y z ⇒ o.leq x z =
  fun o x y z h1 h2 {
    use o.order x y; use o.order y z; use o.order x z;
    use leq_trans64 (o.code x) (o.code y) (o.code z) {} {}; qed }

val index_anti : ∀i, ∀o∈indexes⟨i⟩, ∀x y∈i, o.leq x y ⇒ o.leq y x ⇒ x ≡ y =
  fun o x y h1 h2 {
    use o.order x y; use o.order y x;
    use leq_anti64 (o.code x) (o.code y) {} {}; use o.inj x y {}; qed }

val index_total : ∀i, ∀o∈indexes⟨i⟩, ∀x y∈i, ¬ o.leq x y ⇒ o.leq y x =
  fun o x y h {
    use o.order x y; use o.order y x; use not_leq (o.code x) (o.code y) {}; qed }

val index_between : ∀i a, ∀o∈indexes⟨i⟩, ∀t∈array⟨i,a⟩, ∀lo hi∈index⟨i,t⟩, ∀k∈i,
    o.leq lo k ⇒ o.leq k hi ⇒ inside t k =
  fun o t lo hi k h1 h2 {
    use o.bounds t lo; use o.bounds t hi; use o.bounds t k;
    let a = array_min t; let b = array_max t;
    if o.leq a lo { if o.leq hi b { use index_trans o a lo k {} {}; use index_trans o k hi b {} {}; qed }
                    else { if o.leq a hi { ✂ } else { ✂ } } } else { ✂ }
  }

// The distance between distinct indexes.
val index_pos : ∀i, ∀o∈indexes⟨i⟩, ∀x y∈i, ¬ o.leq y x ⇒ 0u64 < o.dist x y =
  fun o x y h {
    let a = o.code x; let b = o.code y;
    use o.order y x; use not_leq_lt a b {}; use lt_leq a b {};
    use o.diff x y {}; use sub_pos b a {}; qed }

val index_next : ∀i, ∀o∈indexes⟨i⟩, ∀x y∈i, ¬ o.leq y x ⇒
    ((o.leq x (o.shift x 1u64) && o.leq (o.shift x 1u64) y)
     && o.dist (o.shift x 1u64) y < o.dist x y) =
  fun o x y h {
    let a = o.code x; let b = o.code y; let x' = o.shift x 1u64;
    use o.order y x; use not_leq_lt a b {}; use lt_leq a b {};
    use sub_pos b a {}; use pos_leq_one (b - a) {};
    use o.move x y 1u64 {} {}; use next_index a b {}; use lt_leq a (a + 1u64) {};
    use o.order x x'; use o.order x' y; use o.diff x y {}; use o.diff x' y {}; qed }

// There is no index between [x] and the next one.
val index_next_leq : ∀i, ∀o∈indexes⟨i⟩, ∀x y∈i, ¬ o.leq y x ⇒ o.leq (o.shift x 1u64) y =
  fun o x y h {
    use index_next o x y {}; let x' = o.shift x 1u64;
    if o.leq x x' { if o.leq x' y { qed } else { ✂ } } else { ✂ } }

val index_middle : ∀i, ∀o∈indexes⟨i⟩, ∀x y∈i, o.leq x y ⇒ 1u64 < o.dist x y ⇒
    ((o.leq x (o.shift x (o.dist x y / 2u64)) && o.leq (o.shift x (o.dist x y / 2u64)) y)
     && (o.dist x (o.shift x (o.dist x y / 2u64)) < o.dist x y
         && o.dist (o.shift x (o.dist x y / 2u64)) y < o.dist x y)) =
  fun o x y h1 h2 {
    let a = o.code x; let b = o.code y;
    use o.order x y; use o.diff x y {};
    let n = b - a; let d = n / 2u64; let m = o.shift x d;
    use half n {}; use lt_leq d n {}; use o.move x y d {} {};
    if a < b {
      use middle a b {} {}; use middle_size a b {} {};
      use lt_leq a (a + d) {}; use lt_leq (a + d) b {};
      use o.order x m; use o.order m y; use o.diff x m {}; use o.diff m y {}; qed
    } else { use leq_not_lt a b {} {}; use sub_self a; ✂ }
  }

// If the distance is 1, the second index is the next one.
val index_one : ∀i, ∀o∈indexes⟨i⟩, ∀x y∈i, o.leq x y ⇒ o.dist x y ≡ 1u64 ⇒ o.shift x 1u64 ≡ y =
  fun o x y h1 h2 {
    let a = o.code x; let b = o.code y;
    use o.order x y; use o.diff x y {}; use leq_refl64 1u64;
    use o.move x y 1u64 {} {}; use sub_add b a; use add_comm a 1u64;
    use o.inj (o.shift x 1u64) y {}; qed }

// Both parts are not empty.
val index_middle_pos : ∀i, ∀o∈indexes⟨i⟩, ∀x y∈i, o.leq x y ⇒ 1u64 < o.dist x y ⇒
    (0u64 < o.dist x (o.shift x (o.dist x y / 2u64))
     && 0u64 < o.dist (o.shift x (o.dist x y / 2u64)) y) =
  fun o x y h1 h2 {
    let a = o.code x; let b = o.code y;
    use o.order x y; use o.diff x y {};
    let n = b - a; let d = n / 2u64; let m = o.shift x d;
    use half n {}; use lt_leq d n {}; use o.move x y d {} {};
    if a < b {
      use middle a b {} {}; use lt_leq a (a + d) {}; use lt_leq (a + d) b {};
      use o.diff x m {}; use o.diff m y {};
      use sub_pos (a + d) a {}; use sub_pos b (a + d) {}; qed
    } else { use leq_not_lt a b {} {}; use sub_self a; ✂ }
  }

// The distances from an index are ordered like the indexes.
val rec minus_mono : ∀m n k∈nat, m ≤ₙ n ⇒ (m -ₙ k) ≤ₙ (n -ₙ k) =
  fun m n k h {
    case (k, m, n) {
      (Zero, Zero, Zero) → qed
      (Zero, Zero, S[_]) → qed
      (Zero, S[_], Zero) → ✂
      (Zero, S[_], S[_]) → qed
      (S[k], Zero, _)    → let l = n -ₙ S[k]; use zero_leq l; qed
      (S[k], S[m], Zero) → ✂
      (S[k], S[m], S[n]) → use minus_mono m n k {}; qed
    }
  }
val sub_mono : ∀a x y∈uint64, a ≤ x ⇒ x ≤ y ⇒ x - a ≤ y - a =
  fun a x y h1 h2 {
    use leq_trans64 a x y {} {}; use sub_nat x a {}; use sub_nat y a {};
    use leq_nat x y; use leq_nat (x - a) (y - a);
    use minus_mono (to_nat x) (to_nat y) (to_nat a) {}; qed }
val dist_leq : ∀i, ∀ix∈indexes⟨i⟩, ∀x y k∈i, ix.leq x k ⇒ ix.leq k y ⇒
    ix.dist x k ≤ ix.dist x y =
  fun ix x y k h1 h2 {
    use index_trans ix x k y {} {};
    use ix.order x k; use ix.order k y; use ix.order x y; use ix.diff x k {}; use ix.diff x y {};
    sub_mono (ix.code x) (ix.code k) (ix.code y) {} {} }

val rec minus_anti : ∀a b c∈nat, a ≤ₙ b ⇒ (c -ₙ b) ≤ₙ (c -ₙ a) = fun a b c h {
  case (c, a, b) {
    (Zero, Zero, Zero) → qed
    (Zero, Zero, S[_]) → qed
    (Zero, S[_], Zero) → ✂
    (Zero, S[_], S[_]) → qed
    (S[c], Zero, Zero) → use leq_refl S[c]; qed
    (S[c], S[_], Zero) → ✂
    (S[c], Zero, S[b]) → let l = S[b]; use minus_leq S[c] l; qed
    (S[c], S[a], S[b]) → use minus_anti a b c {}; qed
  } }
// A smaller interval.
val dist_inside : ∀i, ∀ix∈indexes⟨i⟩, ∀x y lo hi∈i, ix.leq x lo ⇒ ix.leq lo hi ⇒ ix.leq hi y ⇒
    ix.dist lo hi ≤ ix.dist x y = fun ix x y lo hi h1 h2 h3 {
  use index_trans ix x lo hi {} {}; use dist_leq ix x y hi {} {};
  let a = ix.code x; let b = ix.code lo; let c = ix.code hi;
  use ix.order x lo; use ix.order lo hi; use ix.order x hi; use ix.diff lo hi {}; use ix.diff x hi {};
  use sub_nat c a {}; use sub_nat c b {}; use leq_nat a b; use leq_nat (c - b) (c - a);
  use minus_anti (to_nat a) (to_nat b) (to_nat c) {};
  use leq_trans64 (ix.dist lo hi) (ix.dist x hi) (ix.dist x y) {} {}; qed }

//// The next index //////////////////////////////////////////////////////////

val not_zero64 : ∀d∈uint64, ¬ d =? 0u64 ⇒ 0u64 < d = fun d h {
  use to_nat_zero; use eq_nat d 0u64; use lt_nat 0u64 d;
  case to_nat d { Zero → ✂ | S[n] → qed } }

val sub_next : ∀k q∈uint64, k - (q + 1u64) ≡ (k - q) - 1u64 =
  fun k q {
    let y = k - q; let z = y - 1u64;
    use sub_add y 1u64; use sub_add k q;
    use add_comm q 1u64; use add_assoc z 1u64 q;
    use add_sub z (q + 1u64); qed }

val leq_pred64 : ∀d n∈uint64, ¬ d =? 0u64 ⇒ d ≤ n ⇒ d - 1u64 ≤ n - 1u64 = fun d n h1 h2 {
  use to_nat_zero; use eq_nat n 0u64; use leq_nat d n; use dec64 d {};
  let m = to_nat (d - 1u64);
  if n =? 0u64 { show to_nat d ≡ S[m]; case to_nat n { Zero → ✂ | S[_] → ✂ } } else {
    use dec64 n {}; use leq_nat (d - 1u64) (n - 1u64); qed } }

val leq_succ64 : ∀d n∈uint64, ¬ d =? 0u64 ⇒ ¬ n =? 0u64 ⇒ n - 1u64 ≤ d - 1u64 ⇒ n ≤ d =
  fun d n h1 h2 h {
    use dec64 d {}; use dec64 n {}; use leq_nat n d; use leq_nat (n - 1u64) (d - 1u64); qed }

// The index after [x], when [y] is not [x].
type step⟨ix:τ,x:τ,y:τ⟩ = { code : ix.code (ix.shift x 1u64) ≡ ix.code x + 1u64
  ; below : ix.leq x (ix.shift x 1u64) ; above : ix.leq (ix.shift x 1u64) y
  ; dist : ix.dist (ix.shift x 1u64) y ≡ ix.dist x y - 1u64 ; pos : ¬ ix.dist x y =? 0u64 }
val index_step : ∀i, ∀ix∈indexes⟨i⟩, ∀x y∈i, ix.leq x y ⇒ ¬ ix.leq y x ⇒ step⟨ix,x,y⟩ =
  fun ix x y h1 h2 {
    let a = ix.code x; let b = ix.code y; let z = ix.shift x 1u64; let n = ix.dist x y;
    use ix.order x y; use ix.order y x; use ix.diff x y {};
    use not_leq_lt a b {}; use sub_pos b a {}; use pos_leq_one n {}; use ix.move x y 1u64 {} {};
    use index_next ix x y {}; use sub_next b a; use ix.order z y; use index_next_leq ix x y {};
    use ix.diff z y {}; use lt_nat 0u64 n; use eq_nat n 0u64; use to_nat_zero;
    show ¬ n =? 0u64 using { case to_nat n { Zero → ✂ | S[_] → qed } };
    { code = {}, below = {}, above = {}, dist = {}, pos = {} }
  }
// The distance is 0 if the indexes are the same.
val index_self : ∀i, ∀ix∈indexes⟨i⟩, ∀x∈i, ix.dist x x ≡ 0u64 = fun ix x {
  let a = ix.code x; use leq_refl64 a; use ix.diff x x {}; use sub_self a; qed }
val index_apart : ∀i, ∀ix∈indexes⟨i⟩, ∀x y∈i, ∀d∈uint64, ix.leq x y ⇒ d ≤ ix.dist x y ⇒ ¬ d =? 0u64 ⇒
    ¬ ix.leq y x = fun ix x y d h1 h2 h3 {
  if ix.leq y x {
    use index_anti ix x y {} {}; use index_self ix x; use to_nat_zero; use dec64 d {}; use leq_nat d 0u64;
    let m = to_nat (d - 1u64); ✂
  } else { qed }
}

// One step, then the other ones.
val shift_next : ∀i, ∀ix∈indexes⟨i⟩, ∀x y∈i, ∀m∈uint64, ix.leq x y ⇒ ¬ ix.leq y x ⇒
    ¬ m =? 0u64 ⇒ m ≤ ix.dist x y ⇒ ix.shift (ix.shift x 1u64) (m - 1u64) ≡ ix.shift x m =
  fun ix x y m h1 h2 h3 h4 {
    let z = ix.shift x 1u64; let s = index_step ix x y {} {}; use s.code; use s.above; use s.dist;
    let a = ix.code x; let b = ix.code y; let c = ix.code z; let l = m - 1u64;
    use ix.order x y; use ix.order z y; use ix.diff x y {}; use ix.diff z y {};
    use leq_pred64 m (b - a) {} {}; use ix.move x y m {} {}; use ix.move z y l {} {};
    use add_assoc a 1u64 l; use add_comm 1u64 l; use sub_add m 1u64;
    let u = ix.shift z l; let v = ix.shift x m; use ix.inj u v {}; qed }
val shift_zero : ∀i, ∀ix∈indexes⟨i⟩, ∀x y∈i, ix.leq x y ⇒ ix.shift x 0u64 ≡ x = fun ix x y h {
  let a = ix.code x; let b = ix.code y; use ix.order x y; use ix.diff x y {}; use zero_leq64 (b - a);
  use ix.move x y 0u64 {} {}; use add_zero a; let u = ix.shift x 0u64; use ix.inj u x {}; qed }

val index_zero : ∀i, ∀ix∈indexes⟨i⟩, ∀x y∈i, ix.leq x y ⇒ ix.dist x y ≡ 0u64 ⇒ x ≡ y = fun ix x y h e {
  if ix.leq y x { use index_anti ix x y {} {}; qed } else { use eq_refl64 0u64; let s = index_step ix x y {} {}; ✂ } }
val zero_region : ∀d∈uint64, d ≤ 0u64 ⇒ d ≡ 0u64 = fun d h { use zero_leq64 d; use leq_anti64 d 0u64 {} {}; qed }

// The next index is another one.
val next_apart : ∀i, ∀ix∈indexes⟨i⟩, ∀x y∈i, ix.leq x y ⇒ ¬ ix.leq y x ⇒ ¬ ix.leq (ix.shift x 1u64) x =
  fun ix x y h1 h2 {
    let z = ix.shift x 1u64; let s = index_step ix x y {} {}; use s.code;
    let a = ix.code x; use ix.order x y; use ix.order y x; use not_leq_lt a (ix.code y) {};
    use next_index a (ix.code y) {}; let b = a + 1u64; use lt_not_leq64 a b {}; use ix.order z x; qed }
type at_distance⟨ix:τ,x:τ,y:τ,z:τ,m:τ⟩ = { below : ix.leq x z ; above : ix.leq z y ; dist : ix.dist x z ≡ m }
val index_shift : ∀i, ∀ix∈indexes⟨i⟩, ∀x y∈i, ∀m∈uint64, ix.leq x y ⇒ m ≤ ix.dist x y ⇒
    at_distance⟨ix,x,y,ix.shift x m,m⟩ = fun ix x y m h1 h2 {
  let z = ix.shift x m; let a = ix.code x; let b = ix.code y; use ix.order x y; use ix.diff x y {};
  use ix.move x y m {} {}; use shift_leq a b m {} {}; use ix.order x z; use ix.order z y; use ix.diff x z {};
  use add_comm a m; use add_sub m a; { below = {}, above = {}, dist = {} } }

val shift_dist : ∀i, ∀ix∈indexes⟨i⟩, ∀x y∈i, ix.leq x y ⇒ ix.shift x (ix.dist x y) ≡ y = fun ix x y h {
  let a = ix.code x; let b = ix.code y; let d = ix.dist x y; use ix.order x y; use ix.diff x y {};
  use leq_refl64 d; use ix.move x y d {} {}; use sub_add b a; use add_comm a (b - a);
  let z = ix.shift x d; use ix.inj z y {}; qed }

//// Regions //////////////////////////////////////////////////////////////////

// The [d + 1] elements from the index [p] are in the array.
type fits⟨ix:τ,t:τ,p:τ,d:τ⟩ = ((ix.leq (array_min t) p && ix.leq p (array_max t)) && d ≤ ix.dist p (array_max t)) ≡ true

val fits_first : ∀i a, ∀ix∈indexes⟨i⟩, ∀t∈array⟨i,a⟩, ∀p∈i, ∀d∈uint64, fits⟨ix,t,p,d⟩ ⇒ inside t p =
  fun ix t p d h { use ix.bounds t p; qed }

val fits_next : ∀i a, ∀ix∈indexes⟨i⟩, ∀t∈array⟨i,a⟩, ∀p∈i, ∀d∈uint64, ¬ d =? 0u64 ⇒ fits⟨ix,t,p,d⟩ ⇒
    fits⟨ix,t,ix.shift p 1u64,d - 1u64⟩ = fun ix t p d h1 h2 {
  let hi = array_max t; use index_apart ix p hi d {} {} {}; let s = index_step ix p hi {} {};
  use s.below; use s.above; use s.dist; let q = ix.shift p 1u64;
  use index_trans ix (array_min t) p q {} {}; use leq_pred64 d (ix.dist p hi) {} {}; qed }

val fits_all : ∀i a, ∀ix∈indexes⟨i⟩, ∀t∈array⟨i,a⟩, ix.leq (array_min t) (array_max t) ⇒
    fits⟨ix,t,array_min t,ix.dist (array_min t) (array_max t)⟩ = fun ix t h {
  let p = array_min t; let d = ix.dist p (array_max t); use index_refl ix p; use leq_refl64 d; qed }

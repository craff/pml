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
  // creation of an array, and link with the bounds
  ; bounds : ∀a, ∀t∈array⟨i,a⟩, ∀k∈i,
              inside t k ≡ (o.leq (array_min t) k && o.leq k (array_max t))
  ; init  : ∀a, ∀lo hi∈i, ((∃k, k∈((i | o.leq lo k) | o.leq k hi)) ⇒ a) ⇒ array⟨i,a⟩
  ; inside_init : ∀a, ∀lo hi∈i, ∀f∈((∃k, k∈((i | o.leq lo k) | o.leq k hi)) ⇒ a), ∀k∈i,
              inside (o.init lo hi f) k ≡ (o.leq lo k && o.leq k hi)
  ; get_init : ∀a, ∀lo hi∈i, ∀f∈((∃k, k∈((i | o.leq lo k) | o.leq k hi)) ⇒ a),
              ∀k∈(∃k, k∈((i | o.leq lo k) | o.leq k hi)),
              array_get (o.init lo hi f) k ≡ f k
  ; ⋯ }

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
  , get_init = fun lo hi f k { axiom } }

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
  , get_init = fun lo hi f k { axiom } }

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
  , get_init = fun lo hi f k { axiom } }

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
  , get_init = fun lo hi f k { axiom } }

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
  , get_init = fun lo hi f k { axiom } }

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
  , get_init = fun lo hi f k { axiom } }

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
  , get_init = fun lo hi f k { axiom } }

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
  , get_init = fun lo hi f k { axiom } }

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

val index_total : ∀i, ∀o∈indexes⟨i⟩, ∀x y∈i, (o.leq x y) ≡ false ⇒ o.leq y x =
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
val index_pos : ∀i, ∀o∈indexes⟨i⟩, ∀x y∈i, (o.leq y x) ≡ false ⇒ 0u64 < o.dist x y =
  fun o x y h {
    let a = o.code x; let b = o.code y;
    use o.order y x; use not_leq_lt a b {}; use lt_leq a b {};
    use o.diff x y {}; use sub_pos b a {}; qed }

val index_next : ∀i, ∀o∈indexes⟨i⟩, ∀x y∈i, (o.leq y x) ≡ false ⇒
    ((o.leq x (o.shift x 1u64) && o.leq (o.shift x 1u64) y)
     && o.dist (o.shift x 1u64) y < o.dist x y) =
  fun o x y h {
    let a = o.code x; let b = o.code y; let x' = o.shift x 1u64;
    use o.order y x; use not_leq_lt a b {}; use lt_leq a b {};
    use sub_pos b a {}; use pos_leq_one (b - a) {};
    use o.move x y 1u64 {} {}; use next_index a b {}; use lt_leq a (a + 1u64) {};
    use o.order x x'; use o.order x' y; use o.diff x y {}; use o.diff x' y {}; qed }

// There is no index between [x] and the next one.
val index_next_leq : ∀i, ∀o∈indexes⟨i⟩, ∀x y∈i, (o.leq y x) ≡ false ⇒ o.leq (o.shift x 1u64) y =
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

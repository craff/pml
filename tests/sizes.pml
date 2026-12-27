// Machine integers of all sizes: constants, computations and laws in the proofs.
include lib.bool
include lib.nat
include lib.uint64
include lib.uint8
include lib.uint32
include lib.int64
include lib.int8

val t1 : 250u8 +₈ 10u8 ≡ 4u8 = qed
val t2 : 3u8 -₈ 5u8 ≡ 254u8 = qed
val t3 : 65536u32 *₃₂ 65536u32 ≡ 0u32 = qed
val t4 : 120i8 +ᵢ₈ 10i8 ≡ -126i8 = qed
val t5 : -7i8 /ᵢ₈ 2i8 ≡ -3i8 = qed
val t6 : -7i8 %ᵢ₈ 2i8 ≡ -1i8 = qed
val t7 : (-1i8 <ᵢ₈ 1i8) ≡ true = qed
val t8 : (255u8 <₈ 1u8) ≡ false = qed
val t9 : u8_of_u64 1000u64 ≡ 232u8 = qed
val t10 : i64_to_u64 -1i64 ≡ 18446744073709551615u64 = qed
val t11 : -128i8 /ᵢ₈ -1i8 ≡ -128i8 = qed

// There is no subtyping between the sizes, and the constants must be in the type.
val ¬ bad1 : uint8 = 5u64
val ¬ bad2 : uint8 = 5i8
val ¬ bad3 : uint64 = 5u8
val ¬ bad4 : 5u8 ≡ 5u8 +₈ 1u8 = qed
val ¬ bad5 : int8 ⇒ int8 ⇒ int8 = primitive int8_div

val add_comm8 : ∀x y∈uint8, x +₈ y ≡ y +₈ x = fun x y {
  use u8_add_law x y; use u8_add_law y x; use add_comm (u8_to_u64 x) (u8_to_u64 y); qed
}
val no_overflow : ∀x y∈uint8, u8_to_u64 x + u8_to_u64 y < 256u64 ⇒
                    u8_to_u64 (x +₈ y) ≡ (u8_to_u64 x + u8_to_u64 y) % 256u64 = fun x y h {
  use u8_add_law x y; use u8_to_of (u8_to_u64 x + u8_to_u64 y); qed
}
val quarter : int8 ⇒ int8 = fun x { x /ᵢ₈ 4i8 }

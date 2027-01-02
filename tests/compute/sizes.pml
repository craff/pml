// Machine integers of all sizes in the compiled code: all the operations on numbers near
// the bounds. The results are mixed in one number for each type.
include lib.bool
include lib.nat
include lib.list
include lib.uint64
include lib.uint8
include lib.uint16
include lib.uint32
include lib.int64
include lib.int8
include lib.int16
include lib.int32

val rec print_digits : nat ⇒ uint64 ⇒ {} = fun k n {
  case k {
    Zero → {}
    S[k] → if n =? 0u64 { {} } else {
      print_digits k (n / 2u64);
      if n % 2u64 =? 0u64 { print "0" } else { print "1" } }
  }
}
val show_u64 : uint64 ⇒ {} = fun n { print_digits 64 n; print "\n" }
val rec fold : ∀a b, (a ⇒ b ⇒ a) ⇒ a ⇒ list⟨b⟩ ⇒ a =
  fun f a l { case l { [] → a | x::l → fold f (f a x) l } }
val bit : bool ⇒ uint64 = fun b { if b { 1u64 } else { 0u64 } }
val mix : uint64 ⇒ uint64 ⇒ uint64 = fun h x { h * 31u64 + x }

val nums_u8 : list⟨uint8⟩ = 0u8 :: 1u8 :: 0u8 :: 1u8 :: 2u8 :: 7u8 :: 254u8 :: 255u8 :: 127u8 :: 128u8 :: []
val ops_u8 : uint64 ⇒ uint8 ⇒ uint8 ⇒ uint64 = fun h x y {
  let h = mix h (u8_to_u64 (x +₈ y)); let h = mix h (u8_to_u64 (x -₈ y));
  let h = mix h (u8_to_u64 (x *₈ y));
  let h = mix h (bit (x <₈ y)); let h = mix h (bit (x ≤₈ y)); let h = mix h (bit (x =?₈ y));
  if 0u8 <₈ y { mix (mix h (u8_to_u64 (x /₈ y))) (u8_to_u64 (x %₈ y)) } else { h }
}
val all_u8 : uint64 ⇒ uint8 ⇒ uint64 = fun h x { fold (fun h y { ops_u8 h x y }) h nums_u8 }
close ops_u8 all_u8
val _ : {} = show_u64 (fold all_u8 1u64 nums_u8)

val nums_u16 : list⟨uint16⟩ = 0u16 :: 1u16 :: 0u16 :: 1u16 :: 2u16 :: 7u16 :: 65534u16 :: 65535u16 :: 32767u16 :: 32768u16 :: []
val ops_u16 : uint64 ⇒ uint16 ⇒ uint16 ⇒ uint64 = fun h x y {
  let h = mix h (u16_to_u64 (x +₁₆ y)); let h = mix h (u16_to_u64 (x -₁₆ y));
  let h = mix h (u16_to_u64 (x *₁₆ y));
  let h = mix h (bit (x <₁₆ y)); let h = mix h (bit (x ≤₁₆ y)); let h = mix h (bit (x =?₁₆ y));
  if 0u16 <₁₆ y { mix (mix h (u16_to_u64 (x /₁₆ y))) (u16_to_u64 (x %₁₆ y)) } else { h }
}
val all_u16 : uint64 ⇒ uint16 ⇒ uint64 = fun h x { fold (fun h y { ops_u16 h x y }) h nums_u16 }
close ops_u16 all_u16
val _ : {} = show_u64 (fold all_u16 1u64 nums_u16)

val nums_u32 : list⟨uint32⟩ = 0u32 :: 1u32 :: 0u32 :: 1u32 :: 2u32 :: 7u32 :: 4294967294u32 :: 4294967295u32 :: 2147483647u32 :: 2147483648u32 :: []
val ops_u32 : uint64 ⇒ uint32 ⇒ uint32 ⇒ uint64 = fun h x y {
  let h = mix h (u32_to_u64 (x +₃₂ y)); let h = mix h (u32_to_u64 (x -₃₂ y));
  let h = mix h (u32_to_u64 (x *₃₂ y));
  let h = mix h (bit (x <₃₂ y)); let h = mix h (bit (x ≤₃₂ y)); let h = mix h (bit (x =?₃₂ y));
  if 0u32 <₃₂ y { mix (mix h (u32_to_u64 (x /₃₂ y))) (u32_to_u64 (x %₃₂ y)) } else { h }
}
val all_u32 : uint64 ⇒ uint32 ⇒ uint64 = fun h x { fold (fun h y { ops_u32 h x y }) h nums_u32 }
close ops_u32 all_u32
val _ : {} = show_u64 (fold all_u32 1u64 nums_u32)

val nums_i64 : list⟨int64⟩ = -9223372036854775808i64 :: -9223372036854775807i64 :: 0i64 :: 1i64 :: 2i64 :: 7i64 :: 9223372036854775806i64 :: 9223372036854775807i64 :: -1i64 :: -3i64 :: []
val ops_i64 : uint64 ⇒ int64 ⇒ int64 ⇒ uint64 = fun h x y {
  let h = mix h (i64_to_u64 (x +ᵢ₆₄ y)); let h = mix h (i64_to_u64 (x -ᵢ₆₄ y));
  let h = mix h (i64_to_u64 (x *ᵢ₆₄ y));
  let h = mix h (bit (x <ᵢ₆₄ y)); let h = mix h (bit (x ≤ᵢ₆₄ y)); let h = mix h (bit (x =?ᵢ₆₄ y));
  if y =?ᵢ₆₄ 0i64 { h } else { mix (mix h (i64_to_u64 (x /ᵢ₆₄ y))) (i64_to_u64 (x %ᵢ₆₄ y)) }
}
val all_i64 : uint64 ⇒ int64 ⇒ uint64 = fun h x { fold (fun h y { ops_i64 h x y }) h nums_i64 }
close ops_i64 all_i64
val _ : {} = show_u64 (fold all_i64 1u64 nums_i64)

val nums_i8 : list⟨int8⟩ = -128i8 :: -127i8 :: 0i8 :: 1i8 :: 2i8 :: 7i8 :: 126i8 :: 127i8 :: -1i8 :: -3i8 :: []
val ops_i8 : uint64 ⇒ int8 ⇒ int8 ⇒ uint64 = fun h x y {
  let h = mix h (i64_to_u64 (i8_to_i64 (x +ᵢ₈ y))); let h = mix h (i64_to_u64 (i8_to_i64 (x -ᵢ₈ y)));
  let h = mix h (i64_to_u64 (i8_to_i64 (x *ᵢ₈ y)));
  let h = mix h (bit (x <ᵢ₈ y)); let h = mix h (bit (x ≤ᵢ₈ y)); let h = mix h (bit (x =?ᵢ₈ y));
  if y =?ᵢ₈ 0i8 { h } else { mix (mix h (i64_to_u64 (i8_to_i64 (x /ᵢ₈ y)))) (i64_to_u64 (i8_to_i64 (x %ᵢ₈ y))) }
}
val all_i8 : uint64 ⇒ int8 ⇒ uint64 = fun h x { fold (fun h y { ops_i8 h x y }) h nums_i8 }
close ops_i8 all_i8
val _ : {} = show_u64 (fold all_i8 1u64 nums_i8)

val nums_i16 : list⟨int16⟩ = -32768i16 :: -32767i16 :: 0i16 :: 1i16 :: 2i16 :: 7i16 :: 32766i16 :: 32767i16 :: -1i16 :: -3i16 :: []
val ops_i16 : uint64 ⇒ int16 ⇒ int16 ⇒ uint64 = fun h x y {
  let h = mix h (i64_to_u64 (i16_to_i64 (x +ᵢ₁₆ y))); let h = mix h (i64_to_u64 (i16_to_i64 (x -ᵢ₁₆ y)));
  let h = mix h (i64_to_u64 (i16_to_i64 (x *ᵢ₁₆ y)));
  let h = mix h (bit (x <ᵢ₁₆ y)); let h = mix h (bit (x ≤ᵢ₁₆ y)); let h = mix h (bit (x =?ᵢ₁₆ y));
  if y =?ᵢ₁₆ 0i16 { h } else { mix (mix h (i64_to_u64 (i16_to_i64 (x /ᵢ₁₆ y)))) (i64_to_u64 (i16_to_i64 (x %ᵢ₁₆ y))) }
}
val all_i16 : uint64 ⇒ int16 ⇒ uint64 = fun h x { fold (fun h y { ops_i16 h x y }) h nums_i16 }
close ops_i16 all_i16
val _ : {} = show_u64 (fold all_i16 1u64 nums_i16)

val nums_i32 : list⟨int32⟩ = -2147483648i32 :: -2147483647i32 :: 0i32 :: 1i32 :: 2i32 :: 7i32 :: 2147483646i32 :: 2147483647i32 :: -1i32 :: -3i32 :: []
val ops_i32 : uint64 ⇒ int32 ⇒ int32 ⇒ uint64 = fun h x y {
  let h = mix h (i64_to_u64 (i32_to_i64 (x +ᵢ₃₂ y))); let h = mix h (i64_to_u64 (i32_to_i64 (x -ᵢ₃₂ y)));
  let h = mix h (i64_to_u64 (i32_to_i64 (x *ᵢ₃₂ y)));
  let h = mix h (bit (x <ᵢ₃₂ y)); let h = mix h (bit (x ≤ᵢ₃₂ y)); let h = mix h (bit (x =?ᵢ₃₂ y));
  if y =?ᵢ₃₂ 0i32 { h } else { mix (mix h (i64_to_u64 (i32_to_i64 (x /ᵢ₃₂ y)))) (i64_to_u64 (i32_to_i64 (x %ᵢ₃₂ y))) }
}
val all_i32 : uint64 ⇒ int32 ⇒ uint64 = fun h x { fold (fun h y { ops_i32 h x y }) h nums_i32 }
close ops_i32 all_i32
val _ : {} = show_u64 (fold all_i32 1u64 nums_i32)

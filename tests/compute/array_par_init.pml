// Creation of an array with several tasks: the same elements as with [init].
include lib.bool
include lib.nat
include lib.list
include lib.uint64
include lib.uint64_order
include lib.int8
include lib.uint8
include lib.array
include lib.index
include lib.array_ops
include lib.array_list
include lib.array_part
include lib.array_par_merge
include lib.array_par_init
include lib.array_fill
include lib.string
include lib.string_print
include lib.chars

val rec same_list : ∀a, (a ⇒ a ⇒ bool) ⇒ list⟨a⟩ ⇒ list⟨a⟩ ⇒ bool = fun eq l m {
  case (l, m) { ([], []) → true | (x::l, y::m) → if eq x y { same_list eq l m } else { false } | ([], _::_) → false | (_::_, []) → false } }
val run : ∀i a, nat ⇒ ∀ix∈indexes⟨i⟩, (a ⇒ a ⇒ bool) ⇒ ∀lo hi∈i, values⟨i,a,ix,lo,hi⟩ ⇒ {} = fun tasks ix eq lo hi f {
  let t = array_par_init tasks ix lo hi f;
  print_str (concat (decimal (array_size ix t) :: " " :: []));
  if same_list eq (array_to_list ix (ix.init lo hi f)) (array_to_list ix t) { print "ok\n" } else { print "error\n" } }

val mix : uint64 ⇒ uint64 = fun i { (i * 37u64 + 11u64) % 101u64 }
val odd : uint64 ⇒ bool = fun i { mix i % 2u64 =? 1u64 }
val same_bool : bool ⇒ bool ⇒ bool = fun a b { if a { b } else { if b { false } else { true } } }
val equal : uint64 ⇒ uint64 ⇒ bool = fun x y { x =? y }
val digits : uint64 ⇒ list⟨uint64⟩ = fun i { i :: mix i :: [] }
val of_i8 : int8 ⇒ uint64 = fun k { mix (index_i8.dist -128i8 k) }
val of_u8 : uint8 ⇒ bool = fun k { odd (index_u8.dist 0u8 k) }
val _ : {} = delim {
  run 3 index_u64 equal 5u64 4u64 mix; run 3 index_u64 equal 5u64 5u64 mix; run 2 index_u64 equal 3u64 19u64 mix; run 5 index_u64 equal 3u64 200u64 mix;
  run 0 index_u64 same_bool 3u64 200u64 odd; run 4 index_u64 same_bool 1u64 197u64 odd; run 4 index_u64 (same_list equal) 0u64 120u64 digits;
  run 3 index_i8 equal -128i8 127i8 of_i8; run 3 index_i8 equal -3i8 100i8 of_i8; run 6 index_u8 same_bool 0u8 255u8 of_u8 }

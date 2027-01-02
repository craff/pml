// Polymorphic lists and trees with integers of all sizes and other values: their
// representation is in the header of the blocks.
include lib.bool
include lib.nat
include lib.list
include lib.uint64
include lib.uint8
include lib.uint16
include lib.uint32
include lib.int64
include lib.int8
include lib.int32

val rec print_digits : nat ⇒ uint64 ⇒ {} = fun k n {
  case k {
    Zero → {}
    S[k] → if n =? 0u64 { {} } else {
      print_digits k (n / 2u64);
      if n % 2u64 =? 0u64 { print "0" } else { print "1" } }
  }
}
val show_u64 : uint64 ⇒ {} = fun n { print "b"; print_digits 64 n; print " " }
val show_bool : bool ⇒ {} = fun b { if b { print "yes " } else { print "no " } }
val show_nat : nat ⇒ {} = fun n { print_nat n; print " " }

val rec rev_app : ∀a, list⟨a⟩ ⇒ list⟨a⟩ ⇒ list⟨a⟩ =
  fun l acc { case l { [] → acc | x::l → rev_app l (x::acc) } }
val rec iter : ∀a, (a ⇒ {}) ⇒ list⟨a⟩ ⇒ {} =
  fun f l { case l { [] → print "\n" | x::l → f x; iter f l } }

val rec to_u64 : nat ⇒ uint64 = fun n { case n { Zero → 0u64 | S[p] → 1u64 + to_u64 p } }

// A map, with two polymorphic fields, and a tree with two values of the same type.
type rec map⟨a,b⟩ = [E ; N of {l : map⟨a,b⟩; k : a; v : b; r : map⟨a,b⟩}]
type rec tree⟨a⟩ = [E ; N of {l : tree⟨a⟩; x : a; r : tree⟨a⟩}
                    ; T of {l : tree⟨a⟩; x : a; m : tree⟨a⟩; y : a; r : tree⟨a⟩}]
val rec build : ∀a b, (nat ⇒ nat ⇒ a) ⇒ (nat ⇒ nat ⇒ b) ⇒ nat ⇒ nat ⇒ map⟨a,b⟩ =
  fun f g d n {
    case d { Zero → E
           | S[p] → let k = f d n; let v = g d n;
                    N[{l = build f g p S[n], k = k, v = v, r = build f g p n}] } }
val rec swap : ∀a b, map⟨a,b⟩ ⇒ map⟨b,a⟩ =
  fun t { case t { E → E | N[c] → N[{l = swap c.r, k = c.v, v = c.k, r = swap c.l}] } }
val rec iter_map : ∀a b, (a ⇒ {}) ⇒ (b ⇒ {}) ⇒ map⟨a,b⟩ ⇒ {} =
  fun f g t { case t { E → {} | N[c] → iter_map f g c.l; f c.k; g c.v; iter_map f g c.r } }
val rec to_tree : ∀a, list⟨a⟩ ⇒ tree⟨a⟩ = fun l {
  case l { [] → E | x::l → case l {
    [] → N[{l = E, x = x, r = E}] | y::l → T[{l = E, x = x, m = to_tree l, y = y, r = E}] } } }
val rec iter_tree : ∀a, (a ⇒ {}) ⇒ tree⟨a⟩ ⇒ {} = fun f t {
  case t { E → {} | N[c] → iter_tree f c.l; f c.x; iter_tree f c.r
         | T[c] → iter_tree f c.l; f c.x; f c.y; iter_tree f c.m; iter_tree f c.r } }
val test : ∀a, (a ⇒ {}) ⇒ list⟨a⟩ ⇒ {} = fun f l {
  let l = rev_app l []; iter f l; iter_tree f (to_tree l) }
close build swap iter_map to_tree iter_tree test rev_app iter

val s_u8 : uint8 ⇒ {} = fun x { show_u64 (u8_to_u64 x) }
val l_u8 : list⟨uint8⟩ = 0u8 :: 1u8 :: 127u8 :: 128u8 :: 255u8 :: []
val _ : {} = test s_u8 l_u8
val s_i8 : int8 ⇒ {} = fun x { show_u64 (i64_to_u64 (i8_to_i64 x)) }
val l_i8 : list⟨int8⟩ = 0i8 :: 1i8 :: -1i8 :: -128i8 :: 127i8 :: []
val _ : {} = test s_i8 l_i8
val s_u16 : uint16 ⇒ {} = fun x { show_u64 (u16_to_u64 x) }
val l_u16 : list⟨uint16⟩ = 0u16 :: 255u16 :: 256u16 :: 32768u16 :: 65535u16 :: []
val _ : {} = test s_u16 l_u16
val s_u32 : uint32 ⇒ {} = fun x { show_u64 (u32_to_u64 x) }
val l_u32 : list⟨uint32⟩ = 0u32 :: 65536u32 :: 2147483648u32 :: 4294967295u32 :: []
val _ : {} = test s_u32 l_u32
val s_i32 : int32 ⇒ {} = fun x { show_u64 (i64_to_u64 (i32_to_i64 x)) }
val l_i32 : list⟨int32⟩ = -1i32 :: -2147483648i32 :: 2147483647i32 :: 5i32 :: []
val _ : {} = test s_i32 l_i32
val s_i64 : int64 ⇒ {} = fun x { show_u64 (i64_to_u64 x) }
val l_i64 : list⟨int64⟩ = -1i64 :: -9223372036854775808i64 :: 7i64 :: []
val _ : {} = test s_i64 l_i64
val s_u64 : uint64 ⇒ {} = fun x { show_u64 (x) }
val l_u64 : list⟨uint64⟩ = 0u64 :: 18446744073709551615u64 :: 4294967296u64 :: []
val _ : {} = test s_u64 l_u64

val _ : {} = test show_bool (true :: false :: true :: [])
val _ : {} = test show_nat (0 :: 3 :: 1 :: [])

val f8 : nat ⇒ nat ⇒ uint8 = fun d n { case n { Zero → 7u8 | S[_] → case d { Zero → 9u8 | S[_] → 200u8 } } }
val fn : nat ⇒ nat ⇒ nat = fun d n { d +ₙ n }
val f64 : nat ⇒ nat ⇒ uint64 = fun d n { to_u64 n * 1000000007u64 + to_u64 d }
val fb : nat ⇒ nat ⇒ bool = fun d n { case n { Zero → true | S[p] → case p { Zero → false | S[_] → true } } }
val _ : {} = iter_map s_u8 show_nat (build f8 fn 3 0); print "\n"
val _ : {} = iter_map show_nat s_u8 (swap (build f8 fn 3 1)); print "\n"
val _ : {} = iter_map s_u64 s_u8 (swap (build f8 f64 3 0)); print "\n"
val _ : {} = iter_map show_bool s_u8 (swap (build f8 fb 3 0)); print "\n"
val _ : {} = iter_map s_u64 show_nat (swap (build fn f64 2 1)); print "\n"
val _ : {} = iter_map s_u8 s_u8 (swap (build f8 f8 2 1)); print "\n"

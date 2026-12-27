// Fields in the header of the blocks: small integers, booleans, constructors.
include lib.bool
include lib.nat
include lib.list
include lib.uint64
include lib.uint8
include lib.uint32
include lib.int64
include lib.int8
include lib.int16

val rec print_digits : nat ⇒ uint64 ⇒ {} = fun k n {
  case k {
    Zero → {}
    S[k] → if n =? 0u64 { {} } else {
      print_digits k (n / 2u64);
      if n % 2u64 =? 0u64 { print "0" } else { print "1" } }
  }
}
val show_u64 : uint64 ⇒ {} = fun n { print "b"; print_digits 64 n; print "\n" }

val rec to_u64 : nat ⇒ uint64 = fun n { case n { Zero → 0u64 | S[p] → 1u64 + to_u64 p } }

// Lists of bytes, of booleans and of numbers of 32 bits.
val rec sum8 : list⟨uint8⟩ ⇒ uint64 ⇒ uint64 =
  fun l a { case l { [] → a | x::l → sum8 l (a * 7u64 + u8_to_u64 x) } }
val rec bytes : nat ⇒ uint8 ⇒ list⟨uint8⟩ =
  fun k x { case k { Zero → [] | S[k] → x :: bytes k (x *₈ 3u8 +₈ 1u8) } }
val _ : {} = show_u64 (sum8 (bytes 20 200u8) 1u64)
val rec bits : list⟨bool⟩ ⇒ uint64 ⇒ uint64 =
  fun l a { case l { [] → a | x::l → bits l (a * 2u64 + (if x { 1u64 } else { 0u64 })) } }
val rec bools : nat ⇒ bool ⇒ list⟨bool⟩ =
  fun k b { case k { Zero → [] | S[p] → b :: bools p (if b { false } else { true }) } }
val _ : {} = show_u64 (bits (bools 9 true) 0u64)
val rec sum32 : list⟨uint32⟩ ⇒ uint64 ⇒ uint64 =
  fun l a { case l { [] → a | x::l → sum32 l (a + u32_to_u64 x) } }
val _ : {} = show_u64 (sum32 (4294967295u32 :: 1073741823u32 :: 0u32 :: 7u32 :: []) 0u64)

// Several constructors with records, and more small fields than the header has.
type dir = [North ; East ; South ; West]
type rec shape = [Dot ; Pt of {x : int16; y : int16; d : dir}
             ; Box of {x : int16; name : nat; b : bool; k : uint64}
             ; Sgl of int8 ; Two of {l : shape; r : shape} ; Dir of dir]
val turn : dir ⇒ dir = fun d {
  case d { North → East | East → South | South → West | West → North } }
val num : dir ⇒ uint64 = fun d {
  case d { North → 1u64 | East → 2u64 | South → 3u64 | West → 4u64 } }
val rec hash : shape ⇒ uint64 = fun s {
  case s {
    Dot    → 5u64
    Pt[p]  → i64_to_u64 (i16_to_i64 p.x *ᵢ₆₄ i16_to_i64 p.y) * 10u64 + num p.d
    Box[c] → let h = i64_to_u64 (i16_to_i64 c.x) + c.k;
             if c.b { h + to_u64 c.name } else { h * 3u64 }
    Sgl[n] → i64_to_u64 (i8_to_i64 n)
    Two[c] → hash c.l * 31u64 + hash c.r
    Dir[d] → num (turn d)
  }
}
val rec grow : nat ⇒ int16 ⇒ dir ⇒ shape = fun n x d {
  case n {
    Zero → Pt[{x = x, y = -3i16, d = d}]
    S[p] →
      case d {
        North → Two[{l = grow p (x +ᵢ₁₆ 1000i16) (turn d), r = Sgl[-7i8]}]
        East  → Two[{l = Box[{x = x, name = n, b = true, k = 99u64}], r = grow p x (turn d)}]
        South → Two[{l = Dir[d], r = grow p (x *ᵢ₁₆ -2i16) (turn d)}]
        West  → Two[{l = Dot, r = grow p x (turn d)}]
      }
  }
}
val _ : {} = show_u64 (hash (grow 11 30000i16 North))
type many = {a : uint8; b : uint8; c : uint8; d : uint8; e : uint8; f : int8; g : bool; n : nat}
val mk : uint8 ⇒ nat ⇒ many = fun x n {
  {a = x, b = x +₈ 1u8, c = x +₈ 2u8, d = x +₈ 3u8, e = x +₈ 4u8, f = -100i8, g = true, n = n} }
val total : many ⇒ uint64 = fun r {
  let h = u8_to_u64 r.a * 256u64 + u8_to_u64 r.b; let h = h * 256u64 + u8_to_u64 r.c;
  let h = h * 256u64 + u8_to_u64 r.d; let h = h * 256u64 + u8_to_u64 r.e;
  h + i64_to_u64 (i8_to_i64 r.f) + (if r.g { 1u64 } else { 0u64 }) + to_u64 r.n }
val _ : {} = show_u64 (total (mk 250u8 3))

// Records of different shapes read by the same projection.
val flag : {on : bool; ⋯} ⇒ uint64 = fun r { if r.on { 1u64 } else { 2u64 } }
val r1 : bool ⇒ {on : bool; z : uint8} = fun b { {on = b, z = 4u8} }
val r2 : bool ⇒ nat ⇒ {on : bool; m : nat} = fun b m { {on = b, m = m} }
val _ : {} = let r = r1 true; let s = r2 false 2;
             show_u64 (flag r + flag s * 4u64 + u8_to_u64 r.z * to_u64 s.m)

// A field with more constructors for some records, and an old record which is changed.
type st = {i : uint8; go : bool; n : nat}
val rec run : nat ⇒ st ⇒ st = fun k r {
  case k {
    Zero → r
    S[k] → run k (update r {i = r.i +₈ 50u8, go = not r.go, n = r.n})
  }
}
val start : uint8 ⇒ nat ⇒ st = fun i n { {i = i, go = true, n = n} }
val _ : {} = let r = run 7 (start 1u8 5); show_u64 (u8_to_u64 r.i + flag {on = r.go} + to_u64 r.n)

// These unary numbers are only built by the runtime.
val rec twice : nat ⇒ uint8 ⇒ uint8 = fun k x { case k { Zero → x | S[k] → twice k (x *₈ 2u8) } }
val _ : {} = show_u64 (u8_to_u64 (twice (to_nat 5u64) 3u8))

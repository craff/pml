// Lists of numbers of several types and lists of strings: the field [hd] contains all of them, but the type of each
// use is known, except in the macro.
include lib.bool
include lib.list
include lib.uint64
include lib.uint8
include lib.int32
include lib.float64
include lib.float_string
include lib.array
include lib.string
include lib.string_print
include lib.chars

def head⟨l:τ,d:τ⟩ = case l { [] → d | x :: _ → x }

val rec sum8 : list⟨uint8⟩ ⇒ uint8 = fun l { case l { [] → 0u8 | x :: l → x +₈ sum8 l } }
val rec sum32 : list⟨int32⟩ ⇒ int32 = fun l { case l { [] → 0i32 | x :: l → x +ᵢ₃₂ sum32 l } }
val rec sumf : list⟨float64⟩ ⇒ float64 = fun l { case l { [] → 0f64 | x :: l → x +ᶠ sumf l } }
val rec sizes : list⟨str⟩ ⇒ uint64 = fun l { case l { [] → 0u64 | x :: l → length x + sizes l } }
val rec with_last : ∀a, a ⇒ list⟨a⟩ ⇒ list⟨a⟩ = fun e l { case l { [] → e :: [] | x :: l → x :: with_last e l } }
val say : str ⇒ {} = fun s { print_str s; print "\n" }
close sum8 sum32 sumf sizes with_last say

val main : {} =
  let a : list⟨uint8⟩ = 250u8 :: 7u8 :: []; let e : uint8 = 3u8; let a : list⟨uint8⟩ = with_last e a;
  let b : list⟨int32⟩ = -2147483000i32 :: 2i32 :: []; let e : int32 = -5i32; let b : list⟨int32⟩ = with_last e b;
  let c : list⟨float64⟩ = 1.25f64 :: []; let e : float64 = 0.5f64; let c : list⟨float64⟩ = with_last e c;
  let d : list⟨str⟩ = "ab" :: []; let d : list⟨str⟩ = with_last (decimal 1234u64) d;
  let l : chars = 'a' :: 'b' :: []; let e : char = 'c'; let l : chars = with_last e l;
  say (decimal (u8_to_u64 (sum8 a)));
  say (if sum32 b =?ᵢ₃₂ -2147483003i32 { "yes" } else { "no" });
  say (f64_to_string (sumf c));
  say (decimal (sizes d));
  say (of_chars l);
  say (concat d);
  say (decimal (u8_to_u64 (head⟨a,0u8⟩)));
  say (head⟨d,"none"⟩)

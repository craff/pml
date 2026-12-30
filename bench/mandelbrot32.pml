// Number of steps before the points leave the Mandelbrot set, with float32.
include lib.bool
include lib.uint64
include lib.uint64_rec
include lib.float32

val size : uint64 = 1000u64
val rec #loop escape : ∀o, sized64⟨o⟩ ⇒ float32 ⇒ float32 ⇒ float32 ⇒ float32 ⇒ uint64 = fun n a b x y {
  case n {
    0u64 → 0u64
    m + 1u64 →
      if x *ᶠ₃₂ x +ᶠ₃₂ y *ᶠ₃₂ y ≤ᶠ₃₂ 4f32 {
        escape m a b (x *ᶠ₃₂ x -ᶠ₃₂ y *ᶠ₃₂ y +ᶠ₃₂ a) (2f32 *ᶠ₃₂ (x *ᶠ₃₂ y) +ᶠ₃₂ b)
      } else { m.int + 1u64 }
  }
}
val rec #loop line : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ uint64 ⇒ uint64 = fun d i sum {
  case d {
    0u64 → sum
    p + 1u64 →
      let size = f32_of_u64 size;
      let a = 3f32 *ᶠ₃₂ f32_of_u64 (p.int + 1u64) /ᶠ₃₂ size -ᶠ₃₂ 2f32;
      let b = 2f32 *ᶠ₃₂ f32_of_u64 i /ᶠ₃₂ size -ᶠ₃₂ 1f32;
      line p i (sum + escape (sized 100u64) a b 0f32 0f32)
  }
}
val rec #loop lines : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ uint64 = fun d sum {
  case d {
    0u64 → sum
    p + 1u64 → lines p (line (sized size) (p.int + 1u64) sum)
  }
}
val print_digit : uint64 ⇒ {} = fun d {
  if d < 5u64 {
    if d < 2u64 { if d =? 0u64 { print "0" } else { print "1" } }
    else { if d =? 2u64 { print "2" } else { if d =? 3u64 { print "3" } else { print "4" } } }
  } else {
    if d < 7u64 { if d =? 5u64 { print "5" } else { print "6" } }
    else { if d =? 7u64 { print "7" } else { if d =? 8u64 { print "8" } else { print "9" } } }
  }
}
val rec print_digits : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ {} = fun k n {
  case k {
    0u64 → {}
    k + 1u64 →
      if 10u64 ≤ n { print_digits k (n / 10u64) } else { {} };
      print_digit (n % 10u64)
  }
}
close size escape line lines print_digits print_digit sized
val main : {} =
  print_digits (sized 20u64) (lines (sized size) 0u64); print "\n"

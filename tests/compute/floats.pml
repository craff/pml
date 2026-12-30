// Floating point numbers in arrays, records, lists and closures, and more than eight arguments.
include lib.nat
include lib.bool
include lib.list
include lib.uint64
include lib.array
include lib.float64
include lib.float32
include tests.compute.print

val show_float : float64 ⇒ {} = fun x {
  print_nat (to_nat (f64_to_u64 (x *ᶠ 10f64) % 100u64)); print " " }
val show32 : float32 ⇒ {} = fun x { show_float (f32_to_f64 x) }

type point⟨a⟩ = { x : a ; y : float64 ; z : float32 }

val rec sum : list⟨float64⟩ ⇒ float64 ⇒ float64 = fun l s {
  case l { [] → s | x :: l → sum l (s +ᶠ x) } }
val rec last : ∀a, list⟨a⟩ ⇒ a ⇒ a = fun l d { case l { [] → d | x :: l → last l x } }
val rec many : nat ⇒ float64 ⇒ float64 ⇒ float64 ⇒ float64 ⇒ float64 ⇒ float64 ⇒ float64
    ⇒ float64 ⇒ float64 ⇒ float32 ⇒ float64 = fun n a b c d e f g h i j {
  case n {
    Zero → a +ᶠ 0.5f64 *ᶠ b +ᶠ 0.25f64 *ᶠ i +ᶠ f32_to_f64 j
    S[n] → many n b c d e f g h i a (j +ᶠ₃₂ 0.25f32)
  }
}
val scale : float64 ⇒ float64 ⇒ float64 = fun k { fun x { k *ᶠ x } }
val get32 : array⟨uint64,float32⟩ ⇒ uint64 ⇒ float32 = fun t i {
  if inside t i { array_get t i } else { f32_nan } }
val get64 : array⟨uint64,float64⟩ ⇒ uint64 ⇒ float64 = fun t i {
  if inside t i { array_get t i } else { f64_nan } }
val swap : ∀a, point⟨a⟩ ⇒ a ⇒ point⟨a⟩ = fun p x { { x = x, y = p.y, z = p.z } }

val main : {} =
  show_float (sum (1.5f64 :: 2.25f64 :: 0.35f64 :: []) 0f64);
  show_float (last (1f64 :: 2.5f64 :: []) 0f64);
  show32 (last (1f32 :: 3.5f32 :: []) 0f32);
  show_float (many 7 1f64 2f64 3f64 4f64 5f64 6f64 7f64 8f64 9f64 0.5f32);
  show_float (scale 3f64 1.5f64);
  let t = array_init 0u64 9u64 (fun i { f32_of_u64 i /ᶠ₃₂ 2f32 });
  show32 (get32 t 7u64);
  let u = array_map (fun x { f64_sqrt (f32_to_f64 x) }) t;
  show_float (get64 u 8u64);
  print_b (f32_is_nan (get32 t 10u64));
  let p = swap { x = 0.5f32, y = 4.75f64, z = 1.5f32 } 2.5f32;
  show32 p.x; show_float p.y; show32 p.z;
  print_b (0f64 =?ᶠ -0f64); print_b (1f64 /ᶠ 0f64 =?ᶠ 1f64 /ᶠ -0f64);
  print_b (f64_nan =?ᶠ f64_nan); print_b (f64_abs -2f64 =?ᶠ 2f64);
  print "\n"

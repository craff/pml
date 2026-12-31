// Functions of C, with their type in PML: it is compared with the one that clang finds.
include lib.bool
include lib.nat
include lib.uint64
include lib.uint32
include lib.int32
include lib.float64

extern "stdlib.h" val abs : int32 ⇒ int32
extern "math.h"   val power : float64 ⇒ float64 ⇒ꜝ float64 = pow
extern "math.h"   val rounded : float64 ⇒ꜝ float64 = nearbyint
extern "ctype.h"  val upper : int32 ⇒ int32 = toupper
extern "stdlib.h" val seed : uint32 ⇒ꜝ {} = srand
extern "stdlib.h" val random : {} ⇒ꜝ int32 = rand
extern "limits.h" val int_max : {} ⇒ int32 = "INT_MAX"
extern "unistd.h" val getpid : {} ⇒ꜝ int32
// A proof is not given to C.
extern "stdlib.h" val positive_abs : ∀x∈int32, 0i32 <ᵢ₃₂ x ⇒ int32 = abs

val test : bool ⇒ {} = fun b { if b { print "ok\n" } else { print "error\n" } }

val main : {} =
  test (abs -5i32 =?ᵢ₃₂ 5i32);
  test (upper 97i32 =?ᵢ₃₂ 65i32);
  test (int_max {} =?ᵢ₃₂ 2147483647i32);
  let x = 7i32; let y = positive_abs x {}; test (y =?ᵢ₃₂ 7i32);
  test (power 2.0f64 10.0f64 =?ᶠ 1024.0f64);
  test (rounded 2.5f64 =?ᶠ 2.0f64);
  seed 1u32; let a = random {}; seed 1u32; let b = random {}; let c = random {};
  test (a =?ᵢ₃₂ b); test (not (b =?ᵢ₃₂ c));
  test (0i32 <ᵢ₃₂ getpid {})

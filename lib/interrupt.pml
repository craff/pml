// Ctrl-C, and the signal SIGTERM. A program that does nothing is stopped at once. After [catch_interrupt], the first signal is
// only remembered: the program looks at it when it wants, and ends by itself. The second one stops it.
include lib.bool
include lib.int32

extern "stdint.h" val c_catch_interrupt : {} ⇒ꜝ int32 = "({ void pml_catch_interrupt(void); pml_catch_interrupt(); 0; })"
extern "stdint.h" val c_is_interrupted : {} ⇒ꜝ int32 = "({ int pml_is_interrupted(void); pml_is_interrupted(); })"

val catch_interrupt : {} ⇒ꜝ {} = fun _ { let _ = c_catch_interrupt {}; {} }
val is_interrupted : {} ⇒ꜝ bool = fun _ { if c_is_interrupted {} =?ᵢ₃₂ 0i32 { false } else { true } }

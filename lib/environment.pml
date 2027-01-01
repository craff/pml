// The variables of the environment of the program.
include lib.bool
include lib.option
include lib.uint64
include lib.int64
include lib.uint8
include lib.array
include lib.string
include lib.file

extern "stdlib.h string.h" val c_variable_size : ∀s∈c_string, {} ⇒ꜝ int64 = "({ char *v = getenv(s); v ? (long long)strlen(v) : -1; })"
extern "stdlib.h string.h" val c_variable_copy : ∀t∈str, ∀s∈c_string, ∀n∈uint64, n ≤ length t ⇒ꜝ { t : same_length⟨t⟩ } =
  "({ char *v = getenv(s); if (v) strncpy(t, v, n); })"

val variable : str ⇒ꜝ option⟨str⟩ = fun name {
  let s = to_c name; let r = c_variable_size s {};
  if r <ᵢ₆₄ 0i64 { none } else {
    let n = i64_to_u64 r;
    if n =? 0u64 { some (array_make 1u64 0u64 0u8) } else {
      let t = array_make 0u64 (n - 1u64) 0u8; if n ≤ length t { let c = c_variable_copy t s n {}; some c.t } else { none } } } }

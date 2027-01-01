// The name of a file asked by a client: it cannot leave the directory which is served, except by a link in this
// directory.
include lib.bool
include lib.option
include lib.list
include lib.nat
include lib.uint64
include lib.uint64_order
include lib.uint64_proofs
include lib.uint64_rec
include lib.uint8
include lib.array
include lib.string
include lib.chars

// These characters have another meaning for a system, or none.
val is_plain : char ⇒ bool = fun c {
  if c ≤₈ 31u8 { false } else { if c =?₈ 127u8 { false } else { if c =?₈ '\\' { false } else { not (c =?₈ ':') } } } }

// After a '/', a name is not empty and does not start with '.': there is no "..", and no hidden file.
val good : str ⇒ uint64 ⇒ bool = fun t i {
  let c = at t i;
  if is_plain c {
    if c =?₈ '/' { let d = at t (i + 1u64); if d =?₈ '.' { false } else { not (d =?₈ '/') } } else { true }
  } else { false } }
val rec #loop good_before : ∀o, sized64⟨o⟩ ⇒ str ⇒ bool = fun k t {
  case k { 0u64 → true | k + 1u64 → if good t k.int { good_before k t } else { false } } }
val safe : str ⇒ bool = fun t { if at t 0u64 =?₈ '/' { good_before (sized (length t)) t } else { false } }
type safe_path = ∃t, t∈(str | safe t)

val before_or_last : ∀m d∈uint64, m < d ⇒ d - 1u64 ≤ m ⇒ ¬ d =? 0u64 ⇒ m ≡ d - 1u64 = fun m d h1 h2 h3 {
  let e = d - 1u64;
  if m ≤ e { use leq_anti64 m e {} {}; qed } else {
    use dec64 d {}; use leq_nat m e; use leq_nat d m; let x = to_nat m; let y = to_nat e; use not_leq_succ x y {};
    show to_nat d ≡ S[y]; show d ≤ m; use lt_not_leq64 m d {}; ✂ } }
val rec good_before_law : ∀o, ∀k∈sized64⟨o⟩, ∀t∈str, good_before k t ⇒ ∀m∈uint64, m < k.int ⇒ good t m = fun k t h m l {
  let d = k.int;
  case k {
    0u64     → use eq_equal d 0u64 {}; use zero_leq64 m; use lt_not_leq64 m d {}; ✂
    k + 1u64 → let e = k.int; if e ≤ m { use before_or_last m d {} {} {}; qed } else { use not_leq_lt m e {}; good_before_law k t {} m {} } } }

// Each character of a safe path is good, so no name in it is "..".
val safe_good : ∀t∈safe_path, ∀m∈uint64, m < length t ⇒ good t m = fun t m h {
  let n = length t; let k = sized n; show k.int ≡ n;
  if at t 0u64 =?₈ '/' { show good_before k t; good_before_law k t {} m {} } else { ✂ } }
val no_parent : ∀t∈safe_path, ∀m∈uint64, m < length t ⇒ at t m =?₈ '/' ⇒ ¬ at t (m + 1u64) =?₈ '.' = fun t m h1 h2 {
  use safe_good t m {}; let c = at t m; if is_plain c { if at t (m + 1u64) =?₈ '.' { show ¬ good t m; ✂ } else { qed } } else { ✂ } }

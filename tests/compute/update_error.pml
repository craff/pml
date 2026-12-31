// Updates in functions that may fail: the errors do not execute anything twice.
include lib.bool
include lib.nat
include lib.uint64
include lib.array
include lib.error
val put_at : array⟨uint64,uint64⟩ ⇒ uint64 ⇒ neg⟨{}⟩ → array⟨uint64,uint64⟩ = fun t i fail {
  if inside t i { array_update t i (i + 1u64) } else { fail {} } }
// The update comes after a [save], in the same function.
val both : uint64 ⇒ uint64 → array⟨uint64,uint64⟩ = fun a b {
  let t : array⟨uint64,uint64⟩ = array_make 0u64 9u64 0u64;
  let c = catch (fun fail { if a < 5u64 { a } else { fail {} } }) (fun _ { 1u64 });
  if inside t c { array_update t c b } else { t } }
val main : {} = let t = delim { both 7u64 3u64 };
  let u = delim { save k { put_at t 4u64 (fun _ { restore k (array_make 0u64 9u64 8u64) }) } };
  if inside u 4u64 { print_nat (to_nat (array_get u 4u64)); print "\n" } else { print "no\n" }

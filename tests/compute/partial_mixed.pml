// The result of [loop] is an integer or a function, and some of its applications are cut in
// two: the function which is returned by the first part may have two representations.
include lib.bool
include lib.nat
include lib.uint64
val rec loop : ∀a, (uint64 ⇒ a ⇒ a) ⇒ nat ⇒ uint64 ⇒ a ⇒ a = fun f n i acc {
  case n { Zero → acc | S[p] → loop f p (i + 1u64) (f i acc) } }

val sum : nat ⇒ uint64 ⇒ uint64 = fun n x { loop (fun i acc { acc * 3u64 + i }) n 1u64 x }
val compose : nat ⇒ uint64 ⇒ uint64 = fun n x {
  loop (fun i (f : uint64 ⇒ uint64) x { f (x + i) }) n 1u64 (fun x { x * 2u64 }) x }
close loop sum compose
val main : {} =
  let n = 3;
  if sum n 2u64 =? 72u64 { print "ok\n" } else { print "wrong\n" };
  if compose n 2u64 =? 16u64 { print "ok\n" } else { print "wrong\n" }

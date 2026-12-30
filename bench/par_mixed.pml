// Two kinds of tasks: half of them allocate small trees, and the others only compute. A collection of the
// first ones must not stop the others.
include lib.bool
include lib.nat
include lib.uint64
include lib.uint64_rec

type rec tree = [ Leaf ; Node of { l : tree ; r : tree } ]
val rec make : nat ⇒ tree = fun d {
  case d { Zero → Node[{ l = Leaf, r = Leaf }] | S[d] → Node[{ l = make d, r = make d }] } }
val rec count : tree ⇒ uint64 = fun t {
  case t { Leaf → 0u64 | Node[c] → count c.l + count c.r + 1u64 } }
val rec trees : nat ⇒ nat ⇒ uint64 = fun k d {
  case k { Zero → count (make d) | S[k] → trees k d + trees k d } }
close make count trees
val rec #loop spin : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ uint64 = fun n x {
  case n { 0u64 → x | p + 1u64 → spin p (u64_and (x * 1103515245u64 + 12345u64) 2147483647u64) } }
close spin
val job : uint64 ⇒ uint64 = fun i {
  if i % 2u64 =? 0u64 { trees 12 8 } else { spin (sized 20000000u64) i } }
// The tasks from [i] to [i + 2^p - 1], where [half] is 2^(p - 1).
val rec jobs : nat ⇒ uint64 ⇒ uint64 ⇒ uint64 = fun p half i {
  case p {
    Zero → job i
    S[p] → let x = parallel { jobs p (half / 2u64) i }; let y = jobs p (half / 2u64) (i + half);
           (force x * 31u64 + y) % 1099511627776u64
  } }
val rec print_digits : nat ⇒ uint64 ⇒ {} = fun k n {
  case k {
    Zero → {}
    S[k] → if n =? 0u64 { {} } else {
      print_digits k (n / 2u64);
      if n % 2u64 =? 0u64 { print "0" } else { print "1" } } } }
close job jobs print_digits
val main : {} = print_digits 64 (jobs 6 32u64 0u64); print "\n"

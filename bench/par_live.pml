// A task builds a large search tree that stays, while the others allocate small trees.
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

type rec search = [ Empty ; Key of { less : search ; key : uint64 ; more : search } ]
val rec insert : search ⇒ uint64 ⇒ search = fun t k {
  case t {
    Empty  → Key[{ less = Empty, key = k, more = Empty }]
    Key[n] → if k < n.key { Key[{ less = insert n.less k, key = n.key, more = n.more }] } else {
             if n.key < k { Key[{ less = n.less, key = n.key, more = insert n.more k }] } else { t } }
  } }
val rec #loop fill : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ search ⇒ search = fun n x t {
  case n { 0u64 → t | p + 1u64 → fill p (u64_and (x * 1103515245u64 + 12345u64) 2147483647u64) (insert t x) } }
val rec hash : search ⇒ uint64 ⇒ uint64 = fun t acc {
  case t { Empty → acc | Key[n] → hash n.more ((hash n.less acc * 31u64 + n.key) % 1099511627776u64) } }
close insert fill hash
val job : uint64 ⇒ uint64 = fun i {
  if i =? 15u64 { hash (fill (sized 200000u64) 1u64 Empty) 0u64 } else { trees 14 8 } }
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
val main : {} = print_digits 64 (jobs 4 8u64 0u64); print "\n"

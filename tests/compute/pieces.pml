// Results which are only read: the fields are returned in registers.
include lib.bool
include lib.nat
include lib.list
include lib.uint64

type l64 = list⟨uint64⟩
val push : uint64 ⇒ l64 ⇒ l64 = fun x l { x::l }
val rec sum : l64 ⇒ uint64 ⇒ uint64 = fun l n { case l { [] → n | x::l → sum l (n * 3u64 + x) } }
val rec up : nat ⇒ l64 ⇒ l64 = fun n l { case n { Zero → l | S[n] → up n (push 1u64 l) } }

// Two values, and some of them are kept during a call.
type two = { a : l64; b : l64 }
val rec split : l64 ⇒ l64 ⇒ l64 ⇒ two = fun l a b {
  case l { [] → { a = a, b = b } | x::l → split l (push x b) a } }
val rec twice : nat ⇒ l64 ⇒ two = fun n l {
  case n { Zero → { a = l, b = [] }
         | S[n] → let r = twice n l; let s = twice n r.a; { a = push 1u64 s.a, b = push 2u64 r.b } } }

// More values than registers for the addresses, integers, and small fields in the header.
type many = { a : l64; b : l64; c : l64; d : nat; x : uint64; even : bool }
val rec several : nat ⇒ l64 ⇒ many = fun n l {
  case n { Zero → { a = l, b = push 7u64 l, c = [], d = 2, x = 5u64, even = true }
         | S[n] → let r = several n l; let s = several n r.b;
                  { a = push r.x s.a, b = r.c, c = push s.x r.b, d = S[r.d], x = r.x + s.x + 1u64
                  , even = not s.even } } }

// Several constructors, and an atom.
type res = [ None ; One of l64 ; Pair of { l : l64 ; n : uint64 } ]
val rec find : nat ⇒ l64 ⇒ res = fun k l {
  case l { [] → None
         | x::m → case k { Zero → One[push x m]
                         | S[k] → case find k m {
                             None    → None
                             One[r]  → Pair[{ l = push 4u64 r, n = x }]
                             Pair[p] → One[push p.n p.l] } } } }
val value : res ⇒ uint64 = fun r {
  case r { None → 0u64 | One[l] → sum l 1u64 | Pair[p] → sum p.l p.n } }
close split twice several find sum up value
val say : bool ⇒ {} = fun b { if b { print "ok\n" } else { print "wrong\n" } }
val main : {} =
  let s = split (up 50 (up 1 [])) [] [];
  print_nat (to_nat (sum s.a 0u64 % 10u64)); print " "; print_nat (to_nat (sum s.b 0u64 % 10u64)); print "\n";
  let t = twice 7 (up 3 []);
  print_nat (to_nat (sum t.a 0u64 % 10u64)); print " "; print_nat (to_nat (sum t.b 0u64 % 10u64)); print "\n";
  let m = several 6 (up 2 []);
  print_nat (to_nat (((sum m.a 0u64 + sum m.b 0u64) + (sum m.c 0u64 + m.x)) % 10u64)); print " ";
  print_nat m.d; say m.even;
  let r = value (find 5 (up 9 [])) + value (find 6 (up 9 [])) + value (find 9 (up 9 []));
  print_nat (to_nat (r % 10u64)); print "\n"

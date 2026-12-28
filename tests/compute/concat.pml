// Concatenation and extraction: new arrays that are filled by copies.
include lib.bool
include lib.nat
include lib.uint64
include lib.uint8
include lib.array
include lib.array_ops
include lib.array_blit
include lib.array_concat
include lib.string
include tests.compute.print

val show_char : char ⇒ {} = fun c {
  if c =?₈ 'a' { print "a" } else { if c =?₈ 'b' { print "b" } else {
  if c =?₈ 'c' { print "c" } else { print "?" }}} }
val show_str : str ⇒ {} = fun s { array_iter show_char s; print "\n" }
val rec repeat : nat ⇒ str ⇒ str = fun n s {
  case n { Zero → "" | S[n] → array_concat s (repeat n s) } }

// Arrays of unary numbers, and mixed arrays.
type mixed = [ A ; N of uint64 ]
val show_nats : array⟨uint64,nat⟩ ⇒ {} = fun t { array_iter (fun n { print_nat n; print " " }) t; print "\n" }
val show_mixed : array⟨uint64,mixed⟩ ⇒ {} = fun t {
  array_iter (fun x { case x { A → print "A " | N[n] → print_nat (to_nat n); print " " } }) t; print "\n" }

val a : mixed = A
val three : mixed = N[3u64]
val four : mixed = N[4u64]
val m1 : array⟨uint64,mixed⟩ = [| a, three |]
val m2 : array⟨uint64,mixed⟩ = [| four, a |]

close repeat array_concat array_sub array_blit
val _ : {} =
  let abc = "abc"; let long = repeat 20 abc;
  show_str (array_concat abc "ba"); show_str (array_concat "" abc); show_str (array_concat abc "");
  show_str (repeat 5 abc); show_str (array_sub abc 1u64 2u64); show_str (array_sub abc 1u64 9u64);
  show_str (array_sub abc 2u64 1u64); show_str (array_sub long 55u64 99u64);
  show_str abc;
  show_nats (array_concat [| 1, 2 |] [| 3, 4, 5 |]);
  show_nats (array_sub (array_concat [| 1, 2 |] [| 3, 4, 5 |]) 1u64 3u64);
  show_mixed (array_concat m1 m2);
  if length long =? 60u64 { print "ok\n" } else { print "no\n" };
  // copies in arrays that exist already
  let r : str = array_make 0u64 7u64 'c';
  let r = array_blit abc 0u64 r 1u64 1u64; let r = array_blit abc 1u64 r 6u64 1u64;
  let r = array_blit abc 2u64 r 0u64 1u64;
  show_str r;
  let m3 : array⟨uint64,mixed⟩ = array_make 0u64 3u64 a;
  let n : array⟨uint64,nat⟩ = array_make 0u64 4u64 0;
  show_nats (array_blit [| 1, 2, 3 |] 1u64 n 3u64 1u64);
  show_mixed (array_blit m2 0u64 m3 1u64 1u64)

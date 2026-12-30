// Concatenation and extraction: new arrays that are filled by copies.
include lib.bool
include lib.nat
include lib.uint64
include lib.uint8
include lib.int64
include lib.int8
include lib.array
include lib.array_ops
include lib.index
include lib.array_blit
include lib.array_concat
include lib.array_fill
include lib.error
include lib.string
include tests.compute.print

// If there are not enough indexes, the first array, or an empty one.
val concat : ∀i a, indexes⟨i⟩ ⇒ array⟨i,a⟩ ⇒ array⟨i,a⟩ ⇒ array⟨i,a⟩ = fun ix t u {
  delim { catch (fun fail { array_concat ix t u fail }) (fun _ { t }) } }
val sub : ∀i a, indexes⟨i⟩ ⇒ array⟨i,a⟩ ⇒ i ⇒ i ⇒ i ⇒ array⟨i,a⟩ = fun ix t x y q {
  delim { catch (fun fail { array_sub ix t x y q fail }) (fun _ { array_empty ix }) } }

val ix64 : indexes⟨uint64⟩ = index_u64
val show_char : char ⇒ {} = fun c {
  if c =?₈ 'a' { print "a" } else { if c =?₈ 'b' { print "b" } else {
  if c =?₈ 'c' { print "c" } else { print "?" }}} }
val show_str : str ⇒ {} = fun s { array_iter index_u64 show_char s; print "\n" }
val rec repeat : nat ⇒ str ⇒ str = fun n s {
  case n { Zero → "" | S[n] → concat ix64 s (repeat n s) } }

// Arrays of unary numbers, and mixed arrays.
type mixed = [ A ; N of uint64 ]
val show_nats : array⟨uint64,nat⟩ ⇒ {} = fun t { array_iter index_u64 (fun n { print_nat n; print " " }) t; print "\n" }
val show_mixed : array⟨uint64,mixed⟩ ⇒ {} = fun t {
  array_iter index_u64 (fun x { case x { A → print "A " | N[n] → print_nat (to_nat n); print " " } }) t; print "\n" }

val a : mixed = A
val three : mixed = N[3u64]
val four : mixed = N[4u64]
val m1 : array⟨uint64,mixed⟩ = [| a, three |]
val m2 : array⟨uint64,mixed⟩ = [| four, a |]

close repeat concat sub array_blit
val _ : {} =
  let abc = "abc"; let long = repeat 20 abc;
  show_str (concat ix64 abc "ba"); show_str (concat ix64 "" abc); show_str (concat ix64 abc "");
  show_str (repeat 5 abc); show_str (sub ix64 abc 1u64 2u64 0u64); show_str (sub ix64 abc 1u64 9u64 0u64);
  show_str (sub ix64 abc 2u64 1u64 0u64); show_str (sub ix64 long 55u64 99u64 0u64);
  show_str abc;
  show_nats (concat ix64 [| 1, 2 |] [| 3, 4, 5 |]);
  show_nats (sub ix64 (concat ix64 [| 1, 2 |] [| 3, 4, 5 |]) 1u64 3u64 0u64);
  show_mixed (concat ix64 m1 m2);
  if length long =? 60u64 { print "ok\n" } else { print "no\n" };
  // copies in arrays that exist already
  let r : str = array_make 0u64 7u64 'c';
  let r = array_blit ix64 ix64 abc 0u64 r 1u64 1u64; let r = array_blit ix64 ix64 abc 1u64 r 6u64 1u64;
  let r = array_blit ix64 ix64 abc 2u64 r 0u64 1u64;
  show_str r;
  let m3 : array⟨uint64,mixed⟩ = array_make 0u64 3u64 a;
  let n : array⟨uint64,nat⟩ = array_make 0u64 4u64 0;
  show_nats (array_blit ix64 ix64 [| 1, 2, 3 |] 1u64 n 3u64 1u64);
  show_mixed (array_blit ix64 ix64 m2 0u64 m3 1u64 1u64)

// Indexes of 8 bits with a sign, and copies between arrays with different indexes.
type small = array⟨int8,uint8⟩
val show_small : small ⇒ {} = fun t {
  let lo = array_min t; let hi = array_max t;
  if lo ≤ᵢ₈ hi {
    print_nat (to_nat (i64_to_u64 (i8_to_i64 lo) + 128u64)); print " ";
    show_str (array_blit index_i8 ix64 t lo (array_make 0u64 (index_i8.dist lo hi) 'c') 0u64 (index_i8.dist lo hi))
  } else { print "empty\n" } }
val letters : int8 ⇒ int8 ⇒ small = fun lo hi {
  index_i8.init lo hi (fun k { if i8_to_i64 k %ᵢ₆₄ 2i64 =?ᵢ₆₄ 0i64 { 'a' } else { 'b' } }) }
close letters
val _ : {} =
  let t = letters -128i8 -125i8; let u = letters 3i8 5i8;
  show_small t; show_small u; show_small (concat index_i8 t u);
  show_small (sub index_i8 u 4i8 100i8 126i8); show_small (sub index_i8 u 3i8 100i8 126i8);
  let v = sub index_i8 u 3i8 5i8 124i8;
  show_small v; show_small (concat index_i8 v (letters 0i8 0i8));
  show_small (concat index_i8 v (letters 0i8 1i8));
  show_str (array_blit index_i8 ix64 u 4i8 (array_make 0u64 3u64 'c') 2u64 1u64)

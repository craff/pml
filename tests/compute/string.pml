// Iteration on strings and comparison.
include lib.bool
include lib.comparison
include lib.nat
include lib.uint64
include lib.uint8
include lib.array
include lib.index
include lib.array_ops
include lib.string

// Only the characters of these tests are printed.
val show_char : char ⇒ {} = fun c {
  if c =?₈ 'a' { print "a" } else { if c =?₈ 'b' { print "b" } else {
  if c =?₈ 'c' { print "c" } else { if c =?₈ 'A' { print "A" } else {
  if c =?₈ '0' { print "0" } else { if c =?₈ '1' { print "1" } else {
  if c =?₈ '9' { print "9" } else { print "?" }}}}}}} }
val show_str : str ⇒ {} = fun s { array_iter index_u64 show_char s; print "\n" }
val show_cmp : cmp ⇒ {} = fun c {
  case c { Ls → print "<\n" | Eq → print "=\n" | Gr → print ">\n" } }
val _ : {} =
  let abc = "abc"; let long = str_map (fun c { 'a' }) (array_make 0u64 9999u64 'b');
  show_str abc; show_str ""; show_str "a90\x31";
  show_str (array_init 7u64 9u64 (fun i { if i ≤ 8u64 { 'a' } else { 'b' } }));
  show_str (str_map uppercase "a0"); show_str (of_char 'c');
  show_cmp (str_compare abc "abd"); show_cmp (str_compare abc "ab"); show_cmp (str_compare "" "a");
  show_cmp (str_compare "\xffa" "a"); show_cmp (str_compare long (array_make 0u64 9999u64 'a'));
  show_cmp (str_compare long (array_make 0u64 9998u64 'a'));
  if str_equal abc (array_init 5u64 7u64 (fun i { 'a' +₈ u8_of_u64 (i - 5u64) })) {
    print "ok\n" } else { print "no\n" };
  if length long =? 10000u64 { print "ok\n" } else { print "no\n" }

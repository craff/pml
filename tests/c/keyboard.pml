// Keys of a French keyboard, as Wayland describes it, and what they do in a line of text.
include lib.bool
include lib.option
include lib.list
include lib.uint64
include lib.string
include lib.string_print
include lib.chars
include lib.environment
include lib.event
include lib.keyboard
include lib.edit
val close french : str =
"xkb_keycodes \"x\" {
  <AE02> = 11; <AD01> = 24; <AD03> = 26; <AD11> = 34; <RTRN> = 36; <BKSP> = 22; <KP4> = 83; <LEFT> = 113;
};
xkb_symbols \"x\" {
  key <AE02> { type[group1]= \"FOUR_LEVEL\", symbols[Group1]= [ eacute, 2, asciitilde, oneeighth ], symbols[Group2]= [ 2, at ] };
  key <AD01> { [ a, A, ae, AE ], [ q, Q ] };
  key <AD03> { [ e, E, EuroSign, cent ] };
  key <AD11> { [ dead_circumflex, dead_diaeresis ] };
  key <RTRN> { [ Return ] };
  key <BKSP> { [ BackSpace, BackSpace ] };
  key  <KP4> { [ KP_Left, KP_4 ] };
  key <LEFT> { [ Left ] };
};"
type press = { number : uint64 ; group : uint64 ; bits : uint64 }
val rec type_keys : list⟨press⟩ ⇒ uint64 ⇒ edit ⇒ edit = fun l dead e {
  case l {
    []     → e
    p :: l →
      let r = press_key (symbols_of french p.number p.group) (modifiers_of p.bits) dead;
      type_keys l r.dead (case r.event { Key[k] → edit_key e k | Other → e | Paste[_] → e | Draw → e | Close → e | Move[_] → e | Press[_] → e | Release[_] → e | Size[_] → e }) } }
val hit : uint64 ⇒ uint64 ⇒ press = fun n bits { { number = n, group = 0u64, bits = bits } }
val test : list⟨press⟩ ⇒ str ⇒ {} = fun l s {
  let r = type_keys l 0u64 { text = "", cursor = { at = 0u64, mark = 0u64 } };
  if str_equal r.text s { {} } else { print "WRONG: "; print_str r.text; print " and not "; print_str s; print "\n" } }
val main : {} =
  // the checker stops at a function of C
  let _ = variable "HOME";
  test (hit 24u64 0u64 :: hit 24u64 1u64 :: hit 24u64 2u64 :: hit 24u64 3u64 :: hit 24u64 128u64 :: []) "aAAaæ";
  test (hit 11u64 0u64 :: hit 11u64 1u64 :: hit 11u64 128u64 :: hit 26u64 128u64 :: []) "é2~€";
  test (hit 34u64 0u64 :: hit 26u64 0u64 :: hit 34u64 1u64 :: hit 26u64 1u64 :: hit 34u64 0u64 :: hit 34u64 0u64 :: []) "êË^";
  test (hit 83u64 16u64 :: hit 24u64 0u64 :: hit 83u64 0u64 :: hit 11u64 0u64 :: hit 36u64 0u64 :: []) "4éa";
  test (hit 11u64 0u64 :: hit 24u64 0u64 :: hit 113u64 0u64 :: hit 22u64 0u64 :: []) "a";
  test (hit 24u64 0u64 :: hit 24u64 0u64 :: hit 24u64 4u64 :: hit 11u64 0u64 :: []) "é";
  test (hit 24u64 0u64 :: hit 26u64 0u64 :: hit 113u64 1u64 :: hit 24u64 1u64 :: []) "aA";
  test ({ number = 24u64, group = 1u64, bits = 0u64 } :: { number = 26u64, group = 1u64, bits = 0u64 } :: []) "qe";
  print "ok\n"

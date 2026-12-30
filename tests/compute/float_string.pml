// Conversions between floating point numbers and strings.
include lib.option
include lib.list
include lib.uint64
include lib.string
include lib.string_print
include lib.float64
include lib.float32
include lib.float_string

val write : float64 ⇒ {} = fun x {
  print_str (f64_to_string x); print " "; print_str (f64_to_hexa x); print "\n" }
val parse : str ⇒ {} = fun s {
  case f64_of_string s { None → print "None\n" | Some[x] → write x } }

val main : {} =
  write 0.1f64; write -0f64; write 100f64; write 1e23f64; write 5e-324f64; write 1.7976931348623157e308f64;
  write f64_nan; write (f64_opp f64_infinity); write (0.1f64 +ᶠ 0.2f64);
  print_str (f32_to_string 0.1f32); print " "; print_str (f32_to_hexa 3.4028235e38f32); print "\n";
  parse "0.1"; parse "-12.50e-1"; parse "0x1.8p-3"; parse "1e400"; parse "inf"; parse "1.2.3"; parse "";
  parse "9007199254740993.00000000000000000000000000000000001"

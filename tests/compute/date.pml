// The dates of a few seconds, compared with the ones of Python.
include lib.uint64
include lib.list
include lib.string_print
include lib.date

val say : uint64 ⇒ {} = fun n { print_str (date_text n); print "\n" }
val main : {} =
  say 0u64; say 784111777u64; say 951782399u64; say 951782400u64; say 951868799u64; say 951868800u64; say 978220800u64;
  say 4107542399u64; say 4107542400u64; say 253402300799u64

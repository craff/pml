// The sums and the format of a small picture in PNG. The numbers are the ones of other programs.
include lib.bool
include lib.list
include lib.uint64
include lib.uint8
include lib.string
include lib.string_print
include lib.array
include lib.chars
include lib.picture
include lib.png

// Blue, green, red and nothing.
val small : picture = { width = 2u64, height = 1u64, bytes = "\x03\x02\x01\xff\x06\x05\x04\xff" }
// More than one block.
val large : picture = { width = 200u64, height = 150u64, bytes = array_init 0u64 119999u64 (fun i { u8_of_u64 (i * 7u64 / 5u64) }) }
val main : {} =
  let good = crc32 "123456789" =? 3421780262u64 && adler32 "Wikipedia" =? 300286872u64 && str_equal (rgb_lines small) "\x00\x01\x02\x03\x04\x05\x06"
    && length (png small) =? 75u64 && length (png large) =? 90223u64;
  if good { print "ok\n" } else { print "WRONG\n" }

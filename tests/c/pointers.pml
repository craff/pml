// The form of the mouse: the last drawing counts, and the picture of the nearest size is read in a file of Xcursor.
include lib.bool
include lib.option
include lib.list
include lib.uint64
include lib.string
include lib.string_print
include lib.chars
include lib.event
include lib.wire
include lib.pointer
include lib.pointer_file
include lib.drawing
include lib.control
include lib.app

val box_from : uint64 ⇒ uint64 ⇒ box = fun n size { { left = n, top = n, width = size, height = size } }
val zones : list⟨drawing⟩ = zones_of (pointed (box_from 0u64 50u64) (box_from 0u64 40u64) Grab :: pointed (box_from 10u64 20u64) (box_from 0u64 40u64) Hand :: [])
val is_there : uint64 ⇒ pointer ⇒ bool = fun n k { same_pointer Some[pointer_at zones { x = n, y = n }] k }
// Two pictures of 1 and 2 points, for the sizes 24 and 48.
val image_part : uint64 ⇒ uint64 ⇒ list⟨part⟩ = fun size w {
  W[36u64] :: W[4294770690u64] :: W[size] :: W[1u64] :: W[w] :: W[1u64] :: W[0u64] :: W[0u64] :: W[0u64] :: S[slice "abcdefgh" 0u64 (4u64 * w)] :: [] }
val file : str =
  concat (pack (S["Xcur"] :: W[16u64] :: W[65536u64] :: W[2u64] :: W[4294770690u64] :: W[24u64] :: W[40u64] :: W[4294770690u64] :: W[48u64] :: W[80u64] :: [])
    :: pack (image_part 24u64 1u64) :: pack (image_part 48u64 2u64) :: [])
val has_bytes : str ⇒ uint64 ⇒ str ⇒ bool = fun t size s { case picture_in t size { None → length s =? 0u64 | Some[p] → str_equal p.bytes s } }
val main : {} =
  let good = is_there 5u64 Grab && is_there 15u64 Hand && is_there 35u64 Grab && is_there 45u64 Arrow
    && has_bytes file 20u64 "abcd" && has_bytes file 24u64 "abcd" && has_bytes file 64u64 "abcdefgh" && has_bytes (slice file 0u64 100u64) 48u64 "" && has_bytes "" 24u64 "";
  if good { print "ok\n" } else { print "WRONG\n" }

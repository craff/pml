// Dates as the protocols of Internet write them, from the number of seconds since the first of January 1970.
include lib.bool
include lib.list
include lib.uint64
include lib.uint8
include lib.array
include lib.string
include lib.chars

val two_digits : uint64 ⇒ str = fun n { if n < 10u64 { concat ("0" :: decimal n :: []) } else { decimal n } }
// Three letters for the number [n].
val name_in : str ⇒ uint64 ⇒ str = fun t n { let c = at t (3u64 * n); let d = at t (3u64 * n + 1u64); [| c, d, at t (3u64 * n + 2u64) |] }

type day = { year : uint64 ; month : uint64 ; day : uint64 }
// Periods of 400 years, which start in March: the day that is added is then the last one of a year.
val day_of : uint64 ⇒ day = fun days {
  let z = days + 719468u64; let era = z / 146097u64; let e = z % 146097u64;
  let y = (e - e / 1460u64 + e / 36524u64 - e / 146096u64) / 365u64;
  let d = e - (365u64 * y + y / 4u64 - y / 100u64); let m = (5u64 * d + 2u64) / 153u64;
  let month = if m < 10u64 { m + 3u64 } else { m - 9u64 };
  { year = y + era * 400u64 + (if month ≤ 2u64 { 1u64 } else { 0u64 }), month = month,
    day = d - (153u64 * m + 2u64) / 5u64 + 1u64 } }

// For instance "Sun, 06 Nov 1994 08:49:37 GMT", for the years with four digits.
val date_text : uint64 ⇒ str = fun s {
  let days = s / 86400u64; let r = s % 86400u64; let d = day_of days;
  concat (name_in "SunMonTueWedThuFriSat" ((days + 4u64) % 7u64) :: ", " :: two_digits d.day :: " "
          :: name_in "JanFebMarAprMayJunJulAugSepOctNovDec" (d.month - 1u64) :: " " :: decimal d.year :: " "
          :: two_digits (r / 3600u64) :: ":" :: two_digits (r / 60u64 % 60u64) :: ":" :: two_digits (r % 60u64) :: " GMT" :: []) }

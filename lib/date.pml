// Dates as the protocols of Internet write them, from the number of seconds since the first of January 1970.
include lib.bool
include lib.uint64
include lib.uint8
include lib.array
include lib.string
include lib.chars

type day = { year : uint64 ; month : uint64 ; day : uint64 }
// Periods of 400 years, which start in March: the day that is added is then the last one of a year.
val day_of : uint64 ⇒ day = fun days {
  let z = days + 719468u64; let era = z / 146097u64; let e = z % 146097u64;
  let y = (e - e / 1460u64 + e / 36524u64 - e / 146096u64) / 365u64;
  let d = e - (365u64 * y + y / 4u64 - y / 100u64); let m = (5u64 * d + 2u64) / 153u64;
  let month = if m < 10u64 { m + 3u64 } else { m - 9u64 };
  { year = y + era * 400u64 + (if month ≤ 2u64 { 1u64 } else { 0u64 }), month = month,
    day = d - (153u64 * m + 2u64) / 5u64 + 1u64 } }

val set : str ⇒ uint64 ⇒ char ⇒ str = fun t i c { if inside t i { array_update t i c } else { t } }
val set_two : str ⇒ uint64 ⇒ uint64 ⇒ str = fun t i n { set (set t i (digit (n / 10u64 % 10u64))) (i + 1u64) (digit (n % 10u64)) }
// The three letters number [n] of [names].
val set_name : str ⇒ uint64 ⇒ str ⇒ uint64 ⇒ str = fun t i names n {
  let j = 3u64 * n; set (set (set t i (at names j)) (i + 1u64) (at names (j + 1u64))) (i + 2u64) (at names (j + 2u64)) }

// For instance "Sun, 06 Nov 1994 08:49:37 GMT", for the years with four digits.
val date_text : uint64 ⇒ str = fun s {
  let days = s / 86400u64; let r = s % 86400u64; let d = day_of days;
  let t : str = array_make 0u64 28u64 ' ';
  let t = set (set (set (set (set (set t 3u64 ',') 19u64 ':') 22u64 ':') 26u64 'G') 27u64 'M') 28u64 'T';
  let t = set_name t 0u64 "SunMonTueWedThuFriSat" ((days + 4u64) % 7u64);
  let t = set_name (set_two t 5u64 d.day) 8u64 "JanFebMarAprMayJunJulAugSepOctNovDec" (d.month - 1u64);
  let t = set_two (set_two t 12u64 (d.year / 100u64)) 14u64 d.year;
  set_two (set_two (set_two t 17u64 (r / 3600u64)) 20u64 (r / 60u64 % 60u64)) 23u64 (r % 60u64) }

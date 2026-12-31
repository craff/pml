// The messages of HTTP/1.1, without input nor output: read the header of a request, and write a response.
//
// A header that is not exactly in the grammar is refused: if two programs read the same bytes in different
// ways, an attacker can hide a request in another one.
include lib.bool
include lib.option
include lib.list
include lib.uint64
include lib.uint64_rec
include lib.uint8
include lib.array
include lib.string
include lib.chars

//// Parts of a string, from [i] to [j - 1] ////////////////////////////////////

val at : str ⇒ uint64 ⇒ char = fun t i { if inside t i { array_get t i } else { 0u8 } }
val text : str ⇒ uint64 ⇒ uint64 ⇒ str = fun t i j {
  if i < j { array_init 0u64 (j - i - 1u64) (fun k { at t (i + k) }) } else { "" } }

// The first position of a character such that [p], or [j].
val rec #loop find_from : ∀o, sized64⟨o⟩ ⇒ (char ⇒ bool) ⇒ str ⇒ uint64 ⇒ uint64 = fun k p t i {
  case k { 0u64 → i | k + 1u64 → if p (at t i) { i } else { find_from k p t (i + 1u64) } } }
val find : (char ⇒ bool) ⇒ str ⇒ uint64 ⇒ uint64 ⇒ uint64 = fun p t i j {
  if i < j { find_from (sized (j - i)) p t i } else { j } }
val rec #loop trim_from : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ uint64 = fun k t j {
  case k { 0u64 → j | k + 1u64 → if is_blank (at t (j - 1u64)) { trim_from k t (j - 1u64) } else { j } } }

val is : char ⇒ char ⇒ bool = fun c d { c =?₈ d }
val not_blank : char ⇒ bool = fun c { not (is_blank c) }

// Is this part the word [s], which is in lowercase?
val rec #loop same_from : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ str ⇒ uint64 ⇒ bool = fun k t i s n {
  case k {
    0u64     → true
    k + 1u64 → if lowercase (at t i) =?₈ at s n { same_from k t (i + 1u64) s (n + 1u64) } else { false } } }
val same_word : str ⇒ uint64 ⇒ uint64 ⇒ str ⇒ bool = fun t i j s {
  let n = length s; if j - i =? n { same_from (sized n) t i s 0u64 } else { false } }

// Is [s] one of the words, which are separated by commas?
val rec #loop has_word : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ uint64 ⇒ str ⇒ bool = fun k t i j s {
  case k {
    0u64     → false
    k + 1u64 →
      let e = find (is ',') t i j; let b = find not_blank t i e;
      let q = if b < e { trim_from (sized (e - b)) t e } else { e };
      if same_word t b q s { true } else { if e < j { has_word k t (e + 1u64) j s } else { false } } } }

//// Requests ////////////////////////////////////////////////////////////////

// [only_header] for the method HEAD. The connection is closed after the answer if [keep] is false.
type request = { only_header : bool ; path : str ; query : str ; keep : bool }
// The number is the status of the answer.
type parsed = [ Request of request ; Refused of uint64 ]

type fields = { hosts : uint64 ; close_it : bool ; keep_it : bool ; body : bool ; coded : bool }
type read_fields = [ Fields of fields ; Wrong ]

val is_control : char ⇒ bool = fun c { if c <₈ 32u8 { if c =?₈ 9u8 { false } else { true } } else { c =?₈ 127u8 } }
val ends_name : char ⇒ bool = fun c { c ≤₈ 32u8 || c =?₈ ':' || 127u8 ≤₈ c }
val end_of_line : str ⇒ uint64 ⇒ bool = fun t i { at t i =?₈ '\r' && at t (i + 1u64) =?₈ '\n' }

// The field with the name from [i] to [n - 1], and the value from [b] to [e - 1].
val add_field : str ⇒ uint64 ⇒ uint64 ⇒ uint64 ⇒ uint64 ⇒ fields ⇒ fields = fun t i n b e f {
  if same_word t i n "host" { { f with hosts = f.hosts + 1u64 } } else {
  if same_word t i n "connection" {
    let k = sized (e - b + 1u64);
    let close_it : bool = f.close_it || has_word k t b e "close";
    let keep_it : bool = f.keep_it || has_word k t b e "keep-alive";
    { f with close_it, keep_it }
  } else {
  if same_word t i n "content-length" { let body : bool = if same_word t b e "0" { f.body } else { true }; { f with body } } else {
  if same_word t i n "transfer-encoding" { { f with coded = true } } else { f } } } } }

val rec #loop fields_from : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ uint64 ⇒ fields ⇒ read_fields = fun k t i j f {
  case k {
    0u64     → Wrong
    k + 1u64 →
      let e = find is_control t i j;
      if end_of_line t e {
        if e =? i { Fields[f] } else {
          let n = find ends_name t i e;
          if i < n && at t n =?₈ ':' {
            let b = find not_blank t (n + 1u64) e;
            let q = if b < e { trim_from (sized (e - b)) t e } else { e };
            fields_from k t (e + 2u64) j (add_field t i n b q f) } else { Wrong } } } else { Wrong } } }

val no_field : fields = { hosts = 0u64, close_it = false, keep_it = false, body = false, coded = false }

// [recent] for HTTP/1.1, and not for HTTP/1.0.
val request_of : bool ⇒ bool ⇒ str ⇒ uint64 ⇒ uint64 ⇒ fields ⇒ parsed = fun only recent t p q f {
  if f.coded { Refused[501u64] } else {
  if f.body { Refused[413u64] } else {
  let good_host : bool = if f.hosts =? 0u64 { not recent } else { f.hosts =? 1u64 };
  if not good_host { Refused[400u64] } else {
    let m = find (is '?') t p q;
    let keep : bool = if f.close_it { false } else { recent || f.keep_it };
    Request[{ only_header = only, path = text t p m, query = text t (m + 1u64) q, keep = keep }] } } } }

// The header from [i] to [j - 1], with the empty line at the end.
val parse : str ⇒ uint64 ⇒ uint64 ⇒ parsed = fun t i j {
  let e = find is_control t i j; let m = find (is ' ') t i e; let q = find (is ' ') t (m + 1u64) e;
  if end_of_line t e && i < m && at t (m + 1u64) =?₈ '/' && q < e {
    let method = text t i m; let only = str_equal method "HEAD";
    let version = text t (q + 1u64) e; let recent = str_equal version "HTTP/1.1";
    if recent || str_equal version "HTTP/1.0" {
      case fields_from (sized (j - e)) t (e + 2u64) j no_field {
        Wrong     → Refused[400u64]
        Fields[f] → if only || str_equal method "GET" { request_of only recent t (m + 1u64) q f } else { Refused[501u64] } }
    } else { Refused[505u64] }
  } else { Refused[400u64] } }

// The position after the first empty line.
val rec #loop header_end : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ option⟨uint64⟩ = fun k t i {
  case k {
    0u64     → None
    k + 1u64 → if end_of_line t i && end_of_line t (i + 2u64) { some (i + 4u64) } else { header_end k t (i + 1u64) } } }

//// Responses ///////////////////////////////////////////////////////////////

type response = { status : uint64 ; kind : str ; body : str }
val html : str = "text/html; charset=utf-8"
val page : str ⇒ response = fun s { { status = 200u64, kind = html, body = s } }

val reason : uint64 ⇒ str = fun s {
  case s {
    200u64 → "OK"
    400u64 → "Bad Request"
    404u64 → "Not Found"
    413u64 → "Content Too Large"
    431u64 → "Request Header Fields Too Large"
    501u64 → "Not Implemented"
    505u64 → "HTTP Version Not Supported"
    _      → "" } }
val error_page : uint64 ⇒ response = fun s {
  { status = s, kind = "text/plain", body = concat (decimal s :: " " :: reason s :: "\n" :: []) } }

// The bytes to send.
val write_response : bool ⇒ bool ⇒ response ⇒ str = fun only keep r {
  concat ("HTTP/1.1 " :: decimal r.status :: " " :: reason r.status
          :: "\r\nContent-Type: " :: r.kind :: "\r\nContent-Length: " :: decimal (length r.body)
          :: (if keep { "\r\n\r\n" } else { "\r\nConnection: close\r\n\r\n" })
          :: (if only { "" } else { r.body }) :: []) }

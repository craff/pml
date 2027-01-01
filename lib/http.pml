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
include lib.safe_path

//// Parts of a string, from [i] to [j - 1] ////////////////////////////////////

// Without any function on the indexes: [t] may be changed in place after.
val text : str ⇒ uint64 ⇒ uint64 ⇒ str = fun t i j {
  if i < j { let n = j - i; put_from (sized n) (array_make 0u64 (n - 1u64) ' ') 0u64 t i } else { "" } }

// Is this part exactly [s]?
val rec #loop is_text_from : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ str ⇒ uint64 ⇒ bool = fun k t i s n {
  case k { 0u64 → true | k + 1u64 → if at t i =?₈ at s n { is_text_from k t (i + 1u64) s (n + 1u64) } else { false } } }
val is_text : str ⇒ uint64 ⇒ uint64 ⇒ str ⇒ bool = fun t i j s {
  let n = length s; if j - i =? n { is_text_from (sized n) t i s 0u64 } else { false } }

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

// [only_header] for the method HEAD. The body has [size] bytes, or is cut in pieces if [chunked], and [body] is empty until it is read. The client waits for
// an agreement before it sends the body if [ask]. The connection is closed after the answer if [keep] is false. [target] is the path
// as it was received, and [since] the date of the copy that the client has. [range] is the part of the file that it wants,
// if the date of the file is still [same_date], or with any date if this is empty.
type request = { method : str ; size : uint64 ; chunked : bool ; body : str ; ask : bool ; only_header : bool ; path : str ; target : str ; query : str ; keep : bool ; since : str
               ; range : str ; same_date : str }
// The number is the status of the answer.
type parsed = [ Request of request ; Refused of uint64 ]

// The characters that are written %xy in an address, with two digits in hexadecimal.
val rec decoded : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ uint64 ⇒ option⟨chars⟩ = fun k t i j {
  case k {
    0u64     → some []
    k + 1u64 →
      if j ≤ i { some [] } else {
        let c = at t i; let a = digit_value (at t (i + 1u64)); let b = digit_value (at t (i + 2u64));
        let wrong : bool = 16u64 ≤ a || 16u64 ≤ b;
        if c =?₈ '%' {
          if wrong { None } else {
            case decoded k t (i + 3u64) j { None → None | Some[l] → some (u8_of_u64 (16u64 * a + b) :: l) } }
        } else { case decoded k t (i + 1u64) j { None → None | Some[l] → some (c :: l) } } } } }

type fields = { hosts : uint64 ; close_it : bool ; keep_it : bool ; bytes : option⟨uint64⟩ ; wrong : bool ; expects : bool ; coded : bool ; chunked : bool ; date : str
              ; part : str ; if_range : str }
type read_fields = [ Fields of fields ; Wrong ]

val is_control : char ⇒ bool = fun c { if c <₈ 32u8 { if c =?₈ 9u8 { false } else { true } } else { c =?₈ 127u8 } }
// Is [c] one of the characters of [s]?
val rec #loop one_from : ∀o, sized64⟨o⟩ ⇒ str ⇒ char ⇒ bool = fun k s c {
  case k { 0u64 → false | k + 1u64 → if at s k.int =?₈ c { true } else { one_from k s c } } }
val one_of : str ⇒ char ⇒ bool = fun s c { one_from (sized (length s)) s c }
val is_alnum : char ⇒ bool = fun c { char_between 'a' 'z' (lowercase c) || is_digit c }
// A set of characters: 1 for each of them, so that it is fast to look.
val rec #loop add_chars : ∀o, sized64⟨o⟩ ⇒ (char ⇒ bool) ⇒ str ⇒ str = fun k p s {
  let c = u8_of_u64 k.int;
  let s = if p c && inside s k.int { array_update s k.int 1u8 } else { s };
  case k { 0u64 → s | k + 1u64 → add_chars k p s } }
val set_of : (char ⇒ bool) ⇒ str = fun p { add_chars (sized 255u64) p (array_make 0u64 255u64 0u8) }
val in_set : str ⇒ char ⇒ bool = fun s c { at s (u8_to_u64 c) =?₈ 1u8 }

// The characters of the name of a field, and of the value of Host.
val names : str = set_of (fun c { is_alnum c || one_of "-!#$%&'*+.^_`|~" c })
val hosts : str = set_of (fun c { is_alnum c || one_of ".:-[]_~%!$&'()*+,;=" c })
val ends_name : char ⇒ bool = fun c { not (in_set names c) }
val ends_host : char ⇒ bool = fun c { not (in_set hosts c) }
val ends_target : char ⇒ bool = fun c { c ≤₈ 32u8 || 127u8 ≤₈ c }
val end_of_line : str ⇒ uint64 ⇒ bool = fun t i { at t i =?₈ '\r' && at t (i + 1u64) =?₈ '\n' }

// The number written from [i] to [j - 1], with at most 18 digits.
val rec #loop number_from : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ uint64 ⇒ option⟨uint64⟩ = fun k t i n {
  case k {
    0u64     → some n
    k + 1u64 → let c = at t i; if is_digit c { number_from k t (i + 1u64) (10u64 * n + digit_value c) } else { None } } }
val number : str ⇒ uint64 ⇒ uint64 ⇒ option⟨uint64⟩ = fun t i j {
  if i < j && j - i ≤ 18u64 { number_from (sized (j - i)) t i 0u64 } else { None } }

// The field with the name from [i] to [n - 1], and the value from [b] to [e - 1].
val add_field : str ⇒ uint64 ⇒ uint64 ⇒ uint64 ⇒ uint64 ⇒ fields ⇒ fields = fun t i n b e f {
  if same_word t i n "host" {
    let wrong : bool = f.wrong || find ends_host t b e < e; { f with hosts = f.hosts + 1u64, wrong }
  } else {
  if same_word t i n "connection" {
    let k = sized (e - b + 1u64);
    let close_it : bool = f.close_it || has_word k t b e "close";
    let keep_it : bool = f.keep_it || has_word k t b e "keep-alive";
    { f with close_it, keep_it }
  } else {
  if same_word t i n "content-length" {
    // two sizes are refused, even the same
    case f.bytes {
      Some[_] → { f with wrong = true }
      None    → case number t b e { None → { f with wrong = true } | Some[n] → { f with bytes = some n } } }
  } else {
  if same_word t i n "expect" { let expects = same_word t b e "100-continue"; { f with expects } } else {
  if same_word t i n "transfer-encoding" {
    let chunked : bool = not f.coded && same_word t b e "chunked"; { f with coded = true, chunked }
  } else {
  if same_word t i n "if-modified-since" { { f with date = text t b e } } else {
  if same_word t i n "range" { { f with part = text t b e } } else {
  if same_word t i n "if-range" { { f with if_range = text t b e } } else { f } } } } } } } } }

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

val no_field : fields = { hosts = 0u64, close_it = false, keep_it = false, bytes = None, wrong = false, expects = false, coded = false, chunked = false, date = ""
                        , part = "", if_range = "" }

// The method, which is empty if it is unknown.
val method_of : str ⇒ uint64 ⇒ uint64 ⇒ str = fun t i j {
  if is_text t i j "GET" { "GET" } else { if is_text t i j "HEAD" { "HEAD" } else { if is_text t i j "POST" { "POST" } else {
  if is_text t i j "PUT" { "PUT" } else { if is_text t i j "DELETE" { "DELETE" } else { "" } } } } } }

// [recent] for HTTP/1.1, and not for HTTP/1.0.
val request_of : str ⇒ bool ⇒ str ⇒ uint64 ⇒ uint64 ⇒ fields ⇒ parsed = fun method recent t p q f {
  if f.coded && not f.chunked { Refused[501u64] } else {
  let no_size : bool = case f.bytes { None → true | Some[_] → false };
  if f.wrong || (f.coded && not (recent && no_size)) { Refused[400u64] } else {
  let good_host : bool = if f.hosts =? 0u64 { not recent } else { f.hosts =? 1u64 };
  if not good_host { Refused[400u64] } else {
    let m = find (is '?') t p q;
    let keep : bool = if f.close_it { false } else { recent || f.keep_it };
    let target = if p =? m { "/" } else { text t p m }; let coded = find (is '%') t p m < m;
    case (if coded { decoded (sized (m - p)) t p m } else { some [] }) {
      None    → Refused[400u64]
      Some[l] → Request[{ method = method, size = (case f.bytes { None → 0u64 | Some[n] → n }), chunked = f.chunked, body = "", ask = recent && f.expects,
                          only_header = str_equal method "HEAD", path = (if coded { of_chars l } else { target }), target = target, query = text t (m + 1u64) q,
                          keep = keep, since = f.date, range = f.part, same_date = f.if_range }] } } } } }

// The part of a file of [n] bytes that a client wants: it is always inside the file. The other forms, for instance
// several parts, are ignored, as the standard allows.
type inside⟨n:τ⟩ = ∃p, p∈({ from : uint64 ; size : uint64 } | p.from < n && p.size ≤ n - p.from)
type part⟨n:τ⟩ = [ Whole ; Outside ; Part of inside⟨n⟩ ]
val checked : ∀n∈uint64, uint64 ⇒ uint64 ⇒ part⟨n⟩ = fun n from size {
  let p = { from = from, size = size }; if p.from < n && p.size ≤ n - p.from { Part[p] } else { Outside } }
val part_of : str ⇒ ∀n∈uint64, part⟨n⟩ = fun t n {
  let j = length t; let m = find (is '-') t 6u64 j;
  if j ≤ 6u64 || j ≤ m { Whole } else {
  if not (same_word t 0u64 6u64 "bytes=") { Whole } else {
  if m =? 6u64 {
    case number t 7u64 j { None → Whole | Some[s] → if s =? 0u64 { Outside } else { if s < n { checked n (n - s) s } else { checked n 0u64 n } } }
  } else {
    case number t 6u64 m {
      None    → Whole
      Some[a] →
        if m + 1u64 =? j { checked n a (n - a) } else {
          case number t (m + 1u64) j {
            None    → Whole
            Some[b] → if b < a { Whole } else { let rest = n - a; let d = b - a; checked n a (if d < rest { d + 1u64 } else { rest }) } } } } } } } }

// Where the path begins: a client may write the name of the machine before it, as for a proxy. The path may then be empty.
type path_start = [ Bad ; Path of uint64 ]
val find_path : str ⇒ uint64 ⇒ uint64 ⇒ path_start = fun t i j {
  if at t i =?₈ '/' { Path[i] } else {
    let h = i + 7u64; let p = find ends_host t h j;
    if same_word t i h "http://" && h < p && (p =? j || one_of "/?" (at t p)) { Path[p] } else { Bad } } }

// The header from [i] to [j - 1], with the empty line at the end.
val parse : str ⇒ uint64 ⇒ uint64 ⇒ parsed = fun t i j {
  let e = find is_control t i j; let m = find (is ' ') t i e; let q = find ends_target t (m + 1u64) e;
  case find_path t (m + 1u64) q { Bad → Refused[400u64] | Path[p] →
  if end_of_line t e && i < m && q < e && at t q =?₈ ' ' {
    let method = method_of t i m;
    let recent = is_text t (q + 1u64) e "HTTP/1.1";
    if recent || is_text t (q + 1u64) e "HTTP/1.0" {
      case fields_from (sized (j - e)) t (e + 2u64) j no_field {
        Wrong     → Refused[400u64]
        Fields[f] → if 0u64 < length method { request_of method recent t p q f } else { Refused[501u64] } }
    } else { Refused[505u64] }
  } else { Refused[400u64] } } }

// The position after the first empty line.
val rec #loop header_end : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ option⟨uint64⟩ = fun k t i {
  case k {
    0u64     → None
    k + 1u64 → if end_of_line t i && end_of_line t (i + 2u64) { some (i + 4u64) } else { header_end k t (i + 1u64) } } }

//// A body in pieces ////////////////////////////////////////////////////////

// The end of the line that starts at [i], when the bytes from [j] are not received.
type line = [ Line of uint64 ; Open ; Bad ]
val line_end : str ⇒ uint64 ⇒ uint64 ⇒ line = fun t i j {
  let e = find is_control t i j;
  if e =? j { Open } else {
  if e + 1u64 =? j { if at t e =?₈ '\r' { Open } else { Bad } } else { if end_of_line t e { Line[e] } else { Bad } } } }

val rec #loop hexa_from : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ uint64 ⇒ uint64 = fun k t i n {
  case k { 0u64 → n | k + 1u64 → hexa_from k t (i + 1u64) (16u64 * n + digit_value (at t i)) } }
// The size of a piece, in the line from [i] to [e - 1]: at most 15 digits, and what follows a ';' is ignored.
val piece_size : str ⇒ uint64 ⇒ uint64 ⇒ option⟨uint64⟩ = fun t i e {
  let n = find (fun c { 15u64 < digit_value c }) t i e; let good_end : bool = n =? e || at t n =?₈ ';';
  if i < n && n - i ≤ 15u64 && good_end { some (hexa_from (sized (n - i)) t i 0u64) } else { None } }

// What comes next: the bytes of a piece, or a line with a size, or the empty line after a piece, or the lines after the last one.
type kind_of_line = [ Size ; After ; Last ]
type place = [ Bytes of uint64 ; Text of kind_of_line ]
type step = [ Next of place ; Finished ; Stop of uint64 ]
// After the line from [i] to [e - 1], when the next piece has at most [room] bytes. The number of [Stop] is the status of
// the answer.
val after_line : str ⇒ uint64 ⇒ uint64 ⇒ kind_of_line ⇒ uint64 ⇒ step = fun t i e kind room {
  case kind {
    Size  →
      case piece_size t i e {
        None    → Stop[400u64]
        Some[n] → if room < n { Stop[413u64] } else { if n =? 0u64 { Next[Text[Last]] } else { Next[Bytes[n]] } } }
    After → if e =? i { Next[Text[Size]] } else { Stop[400u64] }
    Last  →
      let n = find ends_name t i e;
      if e =? i { Finished } else { if i < n && at t n =?₈ ':' { Next[Text[Last]] } else { Stop[400u64] } } } }

//// Responses ///////////////////////////////////////////////////////////////

// [more] contains other lines of the header, with "\r\n" before each of them.
type response = { status : uint64 ; kind : str ; body : str ; more : str }
val html : str = "text/html; charset=utf-8"
val page : str ⇒ response = fun s { { status = 200u64, kind = html, body = s, more = "" } }

val reason : uint64 ⇒ str = fun s {
  case s {
    200u64 → "OK"
    206u64 → "Partial Content"
    301u64 → "Moved Permanently"
    304u64 → "Not Modified"
    400u64 → "Bad Request"
    404u64 → "Not Found"
    405u64 → "Method Not Allowed"
    413u64 → "Content Too Large"
    416u64 → "Range Not Satisfiable"
    431u64 → "Request Header Fields Too Large"
    501u64 → "Not Implemented"
    503u64 → "Service Unavailable"
    505u64 → "HTTP Version Not Supported"
    _      → "" } }
val error_page : uint64 ⇒ response = fun s {
  { status = s, kind = "text/plain", body = concat (decimal s :: " " :: reason s :: "\n" :: []), more = "" } }
val redirect : str ⇒ response = fun s { { error_page 301u64 with more = concat ("\r\nLocation: " :: s :: []) } }

// A page, or the file [path] in the directory [root], which has no '/' at the end.
type answer = [ Page of response ; File of { root : str ; path : safe_path } ]
// The file that a client asks. The one of a directory is index.html.
val file_in : str ⇒ request ⇒ answer = fun root q {
  let reads : bool = q.only_header || str_equal q.method "GET";
  if not reads { Page[{ error_page 405u64 with more = "\r\nAllow: GET, HEAD" }] } else {
  let p = q.path; let n = length p;
  let p = if at p (n - 1u64) =?₈ '/' { concat (p :: "index.html" :: []) } else { p };
  if safe p { File[{ root = root, path = p }] } else { Page[error_page 404u64] } } }

// The header of a response with [n] bytes.
val write_header : bool ⇒ uint64 ⇒ str ⇒ uint64 ⇒ str ⇒ str = fun keep status kind n more {
  concat ("HTTP/1.1 " :: decimal status :: " " :: reason status :: "\r\nContent-Type: " :: kind
          :: "\r\nContent-Length: " :: decimal n :: more
          :: (if keep { "\r\n\r\n" } else { "\r\nConnection: close\r\n\r\n" }) :: []) }
// The bytes to send.
val write_response : bool ⇒ bool ⇒ response ⇒ str = fun only keep r {
  let h = write_header keep r.status r.kind (length r.body) r.more;
  if only { h } else { concat (h :: r.body :: []) } }

//// Types of files //////////////////////////////////////////////////////////

val rec #loop kind_in : str ⇒ uint64 ⇒ uint64 ⇒ list⟨{ ends : str ; kind : str }⟩ ⇒ str = fun t i j l {
  case l { [] → "application/octet-stream" | k :: l → if same_word t i j k.ends { k.kind } else { kind_in t i j l } } }
val kinds : list⟨{ ends : str ; kind : str }⟩ =
  { ends = "html", kind = html } :: { ends = "css", kind = "text/css; charset=utf-8" }
  :: { ends = "js", kind = "text/javascript; charset=utf-8" } :: { ends = "png", kind = "image/png" }
  :: { ends = "jpg", kind = "image/jpeg" } :: { ends = "jpeg", kind = "image/jpeg" }
  :: { ends = "svg", kind = "image/svg+xml" } :: { ends = "gif", kind = "image/gif" }
  :: { ends = "webp", kind = "image/webp" } :: { ends = "ico", kind = "image/x-icon" }
  :: { ends = "txt", kind = "text/plain; charset=utf-8" } :: { ends = "json", kind = "application/json" }
  :: { ends = "pdf", kind = "application/pdf" } :: { ends = "wasm", kind = "application/wasm" }
  :: { ends = "woff2", kind = "font/woff2" } :: []
// From the letters after the last '.'.
val rec #loop last_dot : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 = fun k t {
  case k { 0u64 → length t | k + 1u64 → if at t k.int =?₈ '.' { k.int + 1u64 } else { last_dot k t } } }
val kind_of : str ⇒ str = fun t { let n = length t; kind_in t (last_dot (sized n) t) n kinds }

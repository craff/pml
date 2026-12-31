// What the parser of requests accepts and refuses.
include lib.bool
include lib.option
include lib.list
include lib.uint64
include lib.uint64_rec
include lib.uint8
include lib.array
include lib.string
include lib.string_print
include lib.chars
include lib.http

val say : bool ⇒ str = fun b { if b { "yes" } else { "no" } }
val try_it : str ⇒ {} = fun t {
  case header_end (sized (length t)) t 0u64 {
    None    → print "no end\n"
    Some[j] →
      case parse t 0u64 j {
        Refused[s] → print_str (concat (decimal s :: "\n" :: []))
        Request[q] →
          print_str (concat (q.path :: " ? " :: q.query :: ", keep: " :: say q.keep :: ", header: " :: say q.only_header :: "\n" :: [])) } } }

val main : {} =
  try_it "GET / HTTP/1.1\r\nHost: a\r\n\r\n";
  try_it "GET /a/b?c=d?e HTTP/1.1\r\nhost:a\r\nAccept: */*\r\nConnection: foo ,\t Close \r\n\r\n";
  try_it "HEAD / HTTP/1.1\r\nHost: a\r\nContent-Length: 0\r\n\r\nGET";
  try_it "GET / HTTP/1.0\r\n\r\n";
  try_it "GET / HTTP/1.0\r\nConnection: keep-alive\r\n\r\n";
  print "refused\n";
  try_it "GET / HTTP/1.1\r\nHost: a\r\n";
  try_it "GET / HTTP/1.1\r\n\r\n";
  try_it "GET / HTTP/1.1\r\nHost: a\r\nHost: b\r\n\r\n";
  try_it "GET / HTTP/1.1\r\nHost : a\r\n\r\n";
  try_it "GET / HTTP/1.1\r\nHost: a\r\n b: c\r\n\r\n";
  try_it "GET / HTTP/1.1\r\nHost: a\nb: c\r\n\r\n";
  try_it "GET / HTTP/1.1\r\nHost: a\r\nb\r\n\r\n";
  try_it "GET / HTTP/1.1\r\nHost: a\r\nContent-Length: 12\r\n\r\n";
  try_it "GET / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\nContent-Length: 3\r\n\r\n";
  try_it "get / HTTP/1.1\r\nHost: a\r\n\r\n";
  try_it "GET / HTTP/2.0\r\nHost: a\r\n\r\n";
  try_it "GET  / HTTP/1.1\r\nHost: a\r\n\r\n";
  try_it "GET /\r\nHost: a\r\n\r\n";
  try_it "GET / HTTP/1.1 \r\nHost: a\r\n\r\n";
  try_it "\r\n\r\n";
  print_str (write_response false true (page "<p>hello</p>\n"));
  print_str (write_response true false (error_page 404u64))

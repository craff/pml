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
          print_str (concat (q.method :: " " :: q.path :: " ? " :: q.query :: ", keep: " :: say q.keep :: ", header: " :: say q.only_header :: ", size: " :: (if q.chunked { "?" } else { decimal q.size })
                             :: ", ask: " :: say q.ask :: "\n" :: [])) } } }

val try_file : str ⇒ {} = fun p {
  case file_in "r" { method = "GET", size = 0u64, chunked = false, body = "", ask = false, only_header = false, path = p, target = p, query = "", keep = true, since = "", range = "", same_date = "" } {
    Page[r] → print "refused\n"
    File[f] → print_str (concat (f.root :: f.path :: " " :: kind_of f.path :: "\n" :: [])) } }

// The part of a file of 100 bytes
val try_part : str ⇒ {} = fun r {
  case part_of r 100u64 {
    Whole   → print "whole\n"
    Outside → print "outside\n"
    Part[p] → print_str (concat (decimal p.from :: " " :: decimal p.size :: "\n" :: [])) } }

// The size of a piece, in its line.
val try_piece : str ⇒ {} = fun t {
  case line_end t 0u64 (length t) {
    Open    → print "open\n"
    Bad     → print "bad\n"
    Line[e] → case piece_size t 0u64 e { None → print "no size\n" | Some[n] → print_str (concat (decimal n :: "\n" :: [])) } } }

val main : {} =
  try_piece "0\r\n"; try_piece "1aF\r\nabc"; try_piece "a;name=value\r\n"; try_piece "00000000000000f\r\n";
  try_piece "a"; try_piece "a\r"; try_piece ""; try_piece "a\n"; try_piece "a\rb"; try_piece "a\n\r\n";
  try_piece "\r\n"; try_piece "0x1\r\n"; try_piece "-1\r\n"; try_piece "1 \r\n"; try_piece ";a\r\n"; try_piece "ffffffffffffffff\r\n";
  print "requests\n";
  try_part "bytes=0-0"; try_part "bytes=10-19"; try_part "bytes=90-"; try_part "bytes=-7"; try_part "bytes=90-1000";
  try_part "bytes=-1000"; try_part "bytes=99-"; try_part "bytes=100-"; try_part "bytes=-0"; try_part "bytes=100-200";
  print "ignored\n";
  try_part ""; try_part "bytes="; try_part "bytes=-"; try_part "bytes=5-4"; try_part "bytes=1-2,4-5"; try_part "lines=1-2";
  try_part "bytes=a-3"; try_part "bytes=1-99999999999999999999"; try_part "bytes 1-2"; try_part "bytes=1";
  try_it "GET / HTTP/1.1\r\nHost: a\r\n\r\n";
  try_it "GET /a/b?c=d?e HTTP/1.1\r\nhost:a\r\nAccept: */*\r\nConnection: foo ,\t Close \r\n\r\n";
  try_it "HEAD / HTTP/1.1\r\nHost: a\r\nContent-Length: 0\r\n\r\nGET";
  try_it "GET / HTTP/1.0\r\n\r\n";
  try_it "GET / HTTP/1.0\r\nConnection: keep-alive\r\n\r\n";
  try_it "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 12\r\nExpect: 100-continue\r\n\r\nabc";
  try_it "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: Chunked\r\n\r\n";
  try_it "GET / HTTP/1.1\r\nHost: [::1]:8080\r\nX-Odd!#$%&'*+.^_`|~9: 1\r\n\r\n";
  print "refused\n";
  try_it "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 3\r\nContent-Length: 3\r\n\r\n";
  try_it "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: +3\r\n\r\n";
  try_it "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 3,3\r\n\r\n";
  try_it "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 18446744073709551619\r\n\r\n";
  try_it "POST / HTTP/1.1\r\nHost: a\r\nContent-Length:\r\n\r\n";
  try_it "GET / HTTP/1.1\r\nHost: a\r\n";
  try_it "GET / HTTP/1.1\r\n\r\n";
  try_it "GET / HTTP/1.1\r\nHost: a\r\nHost: b\r\n\r\n";
  try_it "GET / HTTP/1.1\r\nHost : a\r\n\r\n";
  try_it "GET / HTTP/1.1\r\nHost: a\r\n b: c\r\n\r\n";
  try_it "GET / HTTP/1.1\r\nHost: a\nb: c\r\n\r\n";
  try_it "GET / HTTP/1.1\r\nHost: a\r\nb\r\n\r\n";
  try_it "GET / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\nContent-Length: 3\r\n\r\n";
  try_it "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: gzip, chunked\r\n\r\n";
  try_it "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\nTransfer-Encoding: chunked\r\n\r\n";
  try_it "POST / HTTP/1.0\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n";
  try_it "GET / HTTP/1.1\r\nHost: a\r\na(b: c\r\n\r\n";
  try_it "GET / HTTP/1.1\r\nHost: a b/c\r\n\r\n";
  try_it "GET / HTTP/1.1\r\nHost: a/b\r\n\r\n";
  try_it "GET /a\tb HTTP/1.1\r\nHost: a\r\n\r\n";
  try_it "GET /\xe9 HTTP/1.1\r\nHost: a\r\n\r\n";
  try_it "get / HTTP/1.1\r\nHost: a\r\n\r\n";
  try_it "GET / HTTP/2.0\r\nHost: a\r\n\r\n";
  try_it "GET  / HTTP/1.1\r\nHost: a\r\n\r\n";
  try_it "GET /\r\nHost: a\r\n\r\n";
  try_it "GET / HTTP/1.1 \r\nHost: a\r\n\r\n";
  try_it "\r\n\r\n";
  try_it "GET /%4 HTTP/1.0\r\n\r\n";
  try_it "GET http://a.b:80/c/d?e HTTP/1.1\r\nHost: a.b:80\r\n\r\n";
  try_it "GET HTTP://a HTTP/1.1\r\nHost: a\r\n\r\n";
  try_it "GET http://a?b=/c HTTP/1.1\r\nHost: a\r\n\r\n";
  try_it "GET http:///a HTTP/1.1\r\nHost: a\r\n\r\n";
  try_it "GET http://me@a/ HTTP/1.1\r\nHost: a\r\n\r\n";
  try_it "GET http: HTTP/1.1\r\nHost: a\r\n\r\n";
  try_it "GET https://a/ HTTP/1.1\r\nHost: a\r\n\r\n";
  print "files\n";
  try_it "GET /%2e%2E/%41 HTTP/1.0\r\n\r\n";
  try_file "/a/b.html"; try_file "/"; try_file "/a..b/c.PNG"; try_file "/../a"; try_file "/a/.."; try_file "/a/.git/b"; try_file "//a"; try_file "a";
  try_file ""; try_file "/a\\..\\b"; try_file "/c:"; try_file "/a\nb";
  print_str (write_response false true (page "<p>hello</p>\n"));
  print_str (write_response true false (error_page 404u64));
  print_str (write_response false true (redirect "/a/"))

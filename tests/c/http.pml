// The server and a client in the same program: a request in two parts with the next one, then a wrong one, then files.
include lib.bool
include lib.list
include lib.uint64
include lib.uint64_order
include lib.uint64_rec
include lib.uint16
include lib.int32
include lib.uint8
include lib.array
include lib.string
include lib.string_print
include lib.chars
include lib.error
include lib.file
include lib.socket
include lib.poll
include lib.scheduler
include lib.tasks
include lib.stop
include lib.http
include lib.http_server

#if windows
extern "stdio.h" val make_pipe : {} ⇒ꜝ int32 = "0"
extern "stdio.h" val remove_pipe : {} ⇒ꜝ int32 = "0"
#else
extern "sys/types.h sys/stat.h" val make_pipe : {} ⇒ꜝ int32 = "mkfifo(\"pml_test_pipe\", 0600)"
extern "unistd.h" val remove_pipe : {} ⇒ꜝ int32 = "unlink(\"pml_test_pipe\")"
#endif

val test : bool ⇒ {} = fun b { if b { print "ok\n" } else { print "error\n" } }

val say : out → connection → str → fails⟨task_error⟩ →ꜝ out = fun out c s fail {
  let n = length s; use leq_refl64 n; send_all out c s n {} fail }

// All that is received until the server closes the connection.
val rec receive_all : ∀o, sized64⟨o⟩ ⇒ out → connection → str → fails⟨task_error⟩ →ꜝ { all : str ; out : out } =
  fun k out c s fail {
    case k {
      0u64     → { all = s, out = out }
      k + 1u64 →
        let r = read_some out c 1000u64 fail;
        if r.count =? 0u64 { { all = s, out = r.out } }
        else { receive_all k r.out c (concat (s :: text r.bytes 0u64 r.count :: [])) fail } } }

// A response without the lines [Date] and [Last-Modified], which change.
val rec kept : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ chars = fun k t i {
  case k {
    0u64     → []
    k + 1u64 →
      let n : uint64 = if at t i =?₈ '\r' {
                if same_word t (i + 2u64) (i + 7u64) "date:" { 37u64 } else {
                if same_word t (i + 2u64) (i + 16u64) "last-modified:" { 46u64 } else { 0u64 } } } else { 0u64 };
      if n =? 0u64 { if i < length t { at t i :: kept k t (i + 1u64) } else { [] } } else { kept k t (i + n) } } }
val no_date : str ⇒ str = fun t { of_chars (kept (sized (length t)) t 0u64) }

// [between] is called when the first part is sent.
val client_with : (out → fails⟨task_error⟩ →ꜝ out) → out → poll → uint16 → uint64 → str → str → str → fails⟨io_error⟩ → fails⟨task_error⟩ →ꜝ out =
  fun between out p port who first second expected io fail {
    let s = connect { ip = localhost, port = port } io; let c = new_connection p s who io;
    let out = ready out c Send fail; connected s io;
    let out = say out c first fail; let out = between out fail; let out = say out c second fail;
    let r = receive_all (sized 100u64) out c "" fail;
    test (str_equal (no_date r.all) expected); close_connection r.out c }
val client : out → poll → uint16 → uint64 → str → str → str → fails⟨io_error⟩ → fails⟨task_error⟩ →ꜝ out =
  fun out p port who first second expected io fail { client_with (fun out fail { out }) out p port who first second expected io fail }

val hello : request ⇒ answer = fun q { if str_equal q.path "/" { Page[page "hello"] } else {
  if str_equal q.method "POST" { Page[page q.body] } else { file_in "." q } } }
val not_found : str = write_response false false (error_page 404u64)

val main : {} =
  try fail {
    let p = new_poll fail; let l = listen { ip = localhost, port = 0u16 } fail; let port = port_of l fail;
    let l = new_connection p l 0u64 fail; let stop : fails⟨task_error⟩ = fun e { fail e.error };
    let limits : limits = { patience = 200u64, max_body = 1000u64, idle = never }; let asked = new_stop fail;
    let service : service = { limits = limits, handler = hello, stop = asked };
    let name = "pml_test_file.txt"; let content = "a file\n"; write_file name content fail; let content = read_file name fail;
    run p (buffer_size - 1u64) (fun out {
      let out = fork out (fun out {
        let two = concat (write_response false true (page "hello") :: not_found :: []);
        let out = client out p port 1000u64 "GET / HTTP/1.1\r\nHost: a\r" "\n\r\nGET /b HTTP/1.1\r\nHost: a\r\nConnection: close\r\n\r\n" two fail stop;
        let out = client out p port 1001u64 "GET /" " HTTP/1.1\r\n\r\n" (write_response false false (error_page 400u64)) fail stop;
        // a client that stops in the middle
        let out = client out p port 1005u64 "GET / HT" "TP" "" fail stop;
        let get = fun name { concat ("GET " :: name :: " HTTP/1.0\r\n\r\n" :: []) };
        let out = client out p port 1002u64 (get "/no_file") "" not_found fail stop;
        // to open a pipe waits for another program
        let _ = make_pipe {}; let out = client out p port 1016u64 (get "/pml_test_pipe") "" not_found fail stop; let _ = remove_pipe {};
        let out = client out p port 1003u64 (get "/a/%2e%2e/pml_test_file.txt") "" not_found fail stop;
        let out = client out p port 1004u64 (get "/%70ml_test_file.txt") "" (concat (write_header false 200u64 "text/plain; charset=utf-8" (length content) "\r\nAccept-Ranges: bytes" :: content :: [])) fail stop;
        let part = "GET /pml_test_file.txt HTTP/1.0\r\nRange: bytes=2-5\r\n\r\n";
        let more = "\r\nAccept-Ranges: bytes\r\nContent-Range: bytes 2-5/7";
        let out = client out p port 1006u64 part "" (concat (write_header false 206u64 "text/plain; charset=utf-8" 4u64 more :: "file" :: [])) fail stop;
        // a body in two pieces, with the next request, then one that is too long
        let first = "POST /p HTTP/1.1\r\nHost: a\r\nContent-Length: 10\r\n\r\n01234";
        let next = "56789POST /p HTTP/1.0\r\nContent-Length: 3\r\n\r\nend";
        let two = concat (write_response false true (page "0123456789") :: write_response false false (page "end") :: []);
        let out = client out p port 1007u64 first next two fail stop;
        let big = "POST /p HTTP/1.1\r\nHost: a\r\nContent-Length: 1001\r\n\r\n";
        let out = client out p port 1008u64 big "" (write_response false false (error_page 413u64)) fail stop;
        // a body in pieces, then one that is too long, and one that is wrong
        let first = "POST /p HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n5\r\n0123";
        let next = "4\r\nA;x=y\r\n56789abcde\r\n0\r\nMore: 1\r\n\r\nPOST /p HTTP/1.0\r\nContent-Length: 3\r\n\r\nend";
        let two = concat (write_response false true (page "0123456789abcde") :: write_response false false (page "end") :: []);
        let out = client out p port 1010u64 first next two fail stop;
        let big = "POST /p HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n1\r\na\r\n3e8\r\n";
        let out = client out p port 1011u64 big "" (write_response false false (error_page 413u64)) fail stop;
        let bad = "POST /p HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nabcd\r\n0\r\n\r\n";
        let out = client out p port 1012u64 bad "" (write_response false false (error_page 400u64)) fail stop;
        // the lines after the body are fields
        let bad = "POST /p HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n0\r\nGET / HTTP/1.1\r\n\r\n";
        let out = client out p port 1013u64 bad "" (write_response false false (error_page 400u64)) fail stop;
        // another client uses the buffer in the middle of a line
        let first = "POST /p HTTP/1.1\r\nHost: a\r\nConnection: close\r\nTransfer-Encoding: chunked\r\n\r\n003";
        let other = fun out error { client out p port 1015u64 (get "/no_file") "" not_found fail error };
        let out = client_with other out p port 1014u64 first "\r\nabc\r\n0\r\n\r\n" (write_response false false (page "abc")) fail stop;
        let wrong = "PUT /p HTTP/1.0\r\nContent-Length: 0\r\n\r\n";
        let no = { error_page 405u64 with more = "\r\nAllow: GET, HEAD" };
        let out = client out p port 1009u64 wrong "" (write_response false false no) fail stop;
        let out = close_connection out l; finish out });
      let out = attempt out (fun out fail { serve_from (sized 1000u64) out l 1u64 service fail }) (fun e { e.out });
      print "ok\n"; finish out }) fail;
    close_poll p }
  with e { print_str (error_name e) }

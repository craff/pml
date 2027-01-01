// A server with four threads, and 300 clients in the main one: each of them sends its number in two pieces and gets it
// back. Then a client that keeps its connection asks the server to stop, and its connection is closed. With only one thread for the whole program, it cannot start.
include lib.bool
include lib.nat
include lib.list
include lib.option
include lib.uint64
include lib.uint64_order
include lib.uint64_rec
include lib.uint16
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

val say : out → connection → str → fails⟨task_error⟩ →ꜝ out = fun out c s fail {
  let n = length s; use leq_refl64 n; send_all out c s n {} fail }
val rec receive_all : ∀o, sized64⟨o⟩ ⇒ out → connection → str → fails⟨task_error⟩ →ꜝ { all : str ; out : out } =
  fun k out c s fail {
    case k {
      0u64     → { all = s, out = out }
      k + 1u64 →
        let r = read_some out c 1000u64 fail;
        if r.count =? 0u64 { { all = s, out = r.out } }
        else { receive_all k r.out c (concat (s :: text r.bytes 0u64 r.count :: [])) fail } } }

val client : out → poll → uint16 → uint64 → fails⟨io_error⟩ → fails⟨task_error⟩ →ꜝ out = fun out p port who io fail {
  let s = connect { ip = localhost, port = port } io; let c = new_connection p s who io; let c = { (c : connection) with patience = 10000u64 };
  let out = ready out c Send fail; connected s io;
  let body = concat ("client number " :: decimal who :: []);
  let out = say out c (concat ("POST / HTTP/1.1\r\nHost: a\r\nConnection: close\r\nContent-Length: " :: decimal (length body) :: "\r\n\r" :: [])) fail;
  let out = say out c (concat ("\n" :: body :: [])) fail;
  let r = receive_all (sized 100u64) out c "" fail; let n = length r.all; let m = length body;
  if m ≤ n { if is_text r.all (n - m) n body { print "ok\n" } else { print "wrong answer\n" } } else { print "no answer\n" };
  close_connection r.out c }
val rec clients : ∀o, sized64⟨o⟩ ⇒ out → poll → uint16 → fails⟨io_error⟩ → fails⟨task_error⟩ →ꜝ out = fun k out p port io fail {
  case k {
    0u64     → out
    k + 1u64 →
      let who = k.int;
      let out = fork out (fun out { let out = client out p port who io fail; finish out }); clients k out p port io fail } }

// The server would keep this connection for ever.
val last_client : out → poll → uint16 → stop → fails⟨io_error⟩ → fails⟨task_error⟩ →ꜝ out = fun out p port asked io fail {
  let s = connect { ip = localhost, port = port } io; let c = new_connection p s 1u64 io; let c = { (c : connection) with patience = 10000u64 };
  let out = ready out c Send fail; connected s io;
  let out = say out c "GET / HTTP/1.1\r\nHost: a\r\n\r\n" fail;
  let r = read_some out c 1000u64 fail; if r.count =? 0u64 { print "no answer\n" } else { print "ok\n" };
  ask_stop asked; let r = read_some r.out c 1000u64 fail;
  if r.count =? 0u64 { print "ok\n" } else { print "wrong answer\n" };
  close_connection r.out c }

val echo : request ⇒ answer = fun q { Page[page q.body] }
val main : {} =
  try fail {
    let s = listen { ip = localhost, port = 0u16 } fail; let port = port_of s fail;
    let asked = new_stop fail; let limits : limits = { patience = never, max_body = 1000u64, idle = never };
    let server = parallel { workers 4 s 1000000u64 { limits = limits, handler = echo, stop = asked } };
    let p = new_poll fail; let stop : fails⟨task_error⟩ = fun e { fail e.error };
    run p 0u64 (fun out { let out = clients (sized 300u64) out p port fail stop; finish out }) fail;
    run p 0u64 (fun out { let out = last_client out p port asked fail stop; finish out }) fail;
    case force server { None → print "ok\n" | Some[e] → print_str (error_name e) } }
  with e { print_str (error_name e) }

// A server and its clients in the same program, with one thread.
include lib.bool
include lib.nat
include lib.uint64
include lib.uint8
include lib.uint16
include lib.uint32
include lib.array
include lib.int32
include lib.list
include lib.string
include lib.string_print
include lib.error
include lib.file
include lib.socket
include lib.poll

val test : bool ⇒ {} = fun b { if b { print "ok\n" } else { print "error\n" } }

val is_later : ∀a, tried⟨a⟩ ⇒ bool = fun r { case r { Later → true | Done[_] → false } }
val has_moved : tried⟨uint64⟩ ⇒ uint64 ⇒ bool = fun r n { case r { Later → false | Done[k] → k =? n } }

val rec has : uint64 ⇒ side ⇒ list⟨event⟩ ⇒ bool = fun k side l {
  case l {
    []     → false
    e :: l → let same : bool = case e.side {
               Receive → case side { Receive → true | Send → false }
               Send    → case side { Receive → false | Send → true } };
             if same { if e.who =? k { true } else { has k side l } } else { has k side l } } }
// Wait for this event. The other ones are forgotten. A connection that is refused takes more than 2 seconds on Windows.
val rec wait_for : nat ⇒ poll ⇒ uint64 ⇒ side ⇒ fails⟨io_error⟩ →ꜝ {} = fun n p k side fail {
  case n { 0 → {} | S[n] → let es = wait p 1000i32 fail; if has k side es { {} } else { wait_for n p k side fail } } }

val main : {} =
  try fail {
    let p = new_poll fail;
    let l = listen { ip = localhost, port = 0u16 } fail; watch p l 1u64 fail;
    let port = port_of l fail;
    let r = accept l fail; test (is_later r); expect p l 1u64 Receive fail;
    let c = connect { ip = localhost, port = port } fail; watch p c 2u64 fail; expect p c 2u64 Send fail;
    // when the connection can be accepted, it is finished for the client too
    wait_for 10 p 1u64 Receive fail; connected c fail;
    case accept l fail {
      Later   → test false
      Done[s] →
        watch p s 3u64 fail; expect p s 3u64 Receive fail;
        let m : str = "hello"; let n = length m; use whole_room m;
        let r = send c m 0u64 n {} fail; test (has_moved r 5u64);
        wait_for 10 p 3u64 Receive fail;
        let t : str = array_make 0u64 99u64 0u8; let k = length t; use whole_room t;
        let r = receive s t 0u64 k {} fail;
        test (has_moved r.count 5u64);
        let t = r.buffer; let k = length t; use whole_room t;
        let r = receive s t 0u64 k {} fail;
        test (is_later r.count);
        close_socket s; close_socket l; close_socket c; close_poll p } }
  with e { print_str (error_name e) };
  // nobody listens
  try fail {
    let c = connect { ip = localhost, port = 1u16 } fail;
    let p = new_poll fail; watch p c 1u64 fail; expect p c 1u64 Send fail; wait_for 10 p 1u64 Send fail; connected c fail; test false }
  with e { test true }

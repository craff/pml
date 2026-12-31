// Two sockets of the same program and three million bytes: more than what the system keeps, so it goes in many parts.
include lib.bool
include lib.nat
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.uint8
include lib.uint16
include lib.uint32
include lib.int32
include lib.array
include lib.index
include lib.array_ops
include lib.string
include lib.string_print
include lib.error
include lib.file
include lib.socket
include lib.poll

val test : bool ⇒ {} = fun b { if b { print "ok\n" } else { print "error\n" } }

// What a side has done, and does it wait ?
type progress = { done : uint64 ; wait : bool ; sum : uint64 }

// The byte number [i] of the stream.
val byte : uint64 ⇒ uint8 = fun i { u8_of_u64 (i % 251u64) }
type state = { i : uint64 ; s : uint64 }
// The first [c] bytes.
val sum_of : str ⇒ uint64 ⇒ uint64 ⇒ uint64 = fun t c s {
  let add : state ⇒ uint8 ⇒ state = fun r x {
    { i = r.i + 1u64, s = if r.i < c { r.s * 31u64 + u8_to_u64 x } else { r.s } } };
  let r = array_fold index_u64 add { i = 0u64, s = s } t; r.s }

val send_some : poll ⇒ socket ⇒ uint64 ⇒ progress ⇒ fails⟨io_error⟩ →ꜝ progress = fun p s size r fail {
  if r.wait { r } else { if size ≤ r.done { r } else {
    let start = r.done;
    let t : str = array_init 0u64 49999u64 (fun i { byte (start + i) });
    let l = length t; let left = size - start; let n = if left ≤ l { left } else { l };
    if room t 0u64 n {
      case send s t 0u64 n {} fail {
        Later   → expect p s 1u64 Send fail; { done = start, wait = true, sum = 0u64 }
        Done[k] → { done = start + k, wait = false, sum = 0u64 } } } else { r } } } }

val receive_some : poll ⇒ socket ⇒ progress ⇒ fails⟨io_error⟩ →ꜝ progress = fun p s r fail {
  if r.wait { r } else {
    let t : str = array_make 0u64 29999u64 0u8; let n = length t; use whole_room t;
    let a = receive s t 0u64 n {} fail; let count = a.count; let b = a.buffer;
    case count {
      Later   → expect p s 2u64 Receive fail; { done = r.done, wait = true, sum = r.sum }
      Done[k] → { done = r.done + k, wait = false, sum = sum_of b k r.sum } } } }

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
val awake : progress ⇒ bool ⇒ progress = fun r b {
  let wait : bool = if b { false } else { r.wait }; { done = r.done, wait = wait, sum = r.sum } }

type both = { sender : progress ; receiver : progress ; waits : uint64 }
val rec loop : ∀o, sized64⟨o⟩ ⇒ poll ⇒ socket ⇒ socket ⇒ uint64 ⇒ both ⇒ fails⟨io_error⟩ →ꜝ both = fun fuel p a b size r fail {
  case fuel {
    0u64 → r
    fuel + 1u64 →
      let sender = send_some p a size r.sender fail; let receiver = receive_some p b r.receiver fail;
      if size ≤ receiver.done { { sender = sender, receiver = receiver, waits = r.waits } } else {
      let idle : bool = if sender.wait { true } else { size ≤ sender.done };
      if (if receiver.wait { idle } else { false }) {
        let es = wait p 5000i32 fail;
        loop fuel p a b size { sender = awake sender (has 1u64 Send es)
                             , receiver = awake receiver (has 2u64 Receive es), waits = r.waits + 1u64 } fail }
      else { loop fuel p a b size { sender = sender, receiver = receiver, waits = r.waits } fail } } } }

val rec expected : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ uint64 ⇒ uint64 = fun n i s {
  case n { 0u64 → s | n + 1u64 → expected n (i + 1u64) (s * 31u64 + u8_to_u64 (byte i)) } }

val main : {} =
  try fail {
    let p = new_poll fail; let l = listen { ip = localhost, port = 0u16 } fail; let port = port_of l fail;
    let c = connect { ip = localhost, port = port } fail; watch p l 0u64 fail; watch p c 1u64 fail;
    expect p l 0u64 Receive fail; wait_for 10 p 0u64 Receive fail;
    case accept l fail {
      Later   → test false
      Done[s] →
        watch p s 2u64 fail;
        let none : progress = { done = 0u64, wait = false, sum = 0u64 };
        let r = loop (sized 1000000u64) p c s 3000000u64 { sender = none, receiver = none, waits = 0u64 } fail;
        test (r.receiver.done =? 3000000u64); test (r.receiver.sum =? expected (sized 3000000u64) 0u64 0u64);
        close_socket c; close_socket s; close_socket l; close_poll p } }
  with e { print_str (error_name e) }

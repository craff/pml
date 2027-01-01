// To ask tasks to stop, from any thread. It is a connection that nobody accepts: closing the side that listens is seen by
// all the threads that look at the other side.
include lib.bool
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.int32
include lib.int64
include lib.uint16
include lib.uint8
include lib.array
include lib.string
include lib.error
include lib.interrupt
include lib.file
include lib.socket
include lib.poll
include lib.scheduler
include lib.tasks

type stop = { seen : socket ; asked : socket }

val new_stop : fails⟨io_error⟩ →ꜝ stop = fun fail {
  let l = listen { ip = localhost, port = 0u16 } fail; let fail : fails⟨io_error⟩ = fun e { close_socket l; fail e };
  let s = connect { ip = localhost, port = port_of l fail } fail; let fail : fails⟨io_error⟩ = fun e { close_socket s; fail e };
  let p = new_poll fail; watch p s 0u64 fail; expect p s 0u64 Send fail; let _ = wait p (-1i32) fail; close_poll p;
  connected s fail; { seen = s, asked = l } }

// Ctrl-C asks the stop too. The system calls a function of C: it closes the side that is seen for reading, or the other one
// on Windows. To forget it gives 1 if it was already called.
#if windows
extern "winsock2.h stdint.h" val c_wake_stop : ∀seen∈socket, ∀asked∈socket, {} ⇒ꜝ int32 =
  "({ int pml_on_interrupt(void (*)(intptr_t, int), intptr_t);
      pml_on_interrupt((void (*)(intptr_t, int))closesocket, (intptr_t)asked); })"
extern "stdint.h" val c_forget_stop : ∀seen∈socket, ∀asked∈socket, {} ⇒ꜝ int32 =
  "({ int pml_on_interrupt(void (*)(intptr_t, int), intptr_t); pml_on_interrupt(0, (intptr_t)asked); })"
// To call only once.
val ask_stop : stop ⇒ꜝ {} = fun s { if c_forget_stop s.seen s.asked {} =?ᵢ₃₂ 0i32 { close_socket s.asked } else { {} } }
#else
extern "sys/socket.h stdint.h" val c_wake_stop : ∀seen∈socket, ∀asked∈socket, {} ⇒ꜝ int32 =
  "({ int pml_on_interrupt(void (*)(intptr_t, int), intptr_t);
      pml_on_interrupt((void (*)(intptr_t, int))shutdown, (intptr_t)seen); })"
extern "stdint.h" val c_forget_stop : ∀seen∈socket, ∀asked∈socket, {} ⇒ꜝ int32 =
  "({ int pml_on_interrupt(void (*)(intptr_t, int), intptr_t); pml_on_interrupt(0, (intptr_t)seen); })"
// To call only once.
val ask_stop : stop ⇒ꜝ {} = fun s { close_socket s.asked }
#endif
val stop_on_interrupt : stop ⇒ꜝ {} = fun s { let _ = c_wake_stop s.seen s.asked {}; catch_interrupt {} }

// When no task looks at it any more.
val close_stop : stop ⇒ꜝ {} = fun s { let _ = c_forget_stop s.seen s.asked {}; close_socket s.seen }

// The tasks that wait for the number [who] are woken up when the stop is asked, if it is not already the case.
val watch_stop : poll ⇒ stop ⇒ uint64 ⇒ fails⟨io_error⟩ →ꜝ {} = fun p s who fail {
  watch p s.seen who fail; expect p s.seen who Receive fail }

type looked = { out : out ; stop : bool }
val is_asked : out → stop →ꜝ looked = fun out s {
  let b = out.buffer; let n = length b; use leq_refl64 n; use first_room b n {}; let r = c_receive s.seen b 0u64 n {}; let e = r.result;
  let stop : bool = if e <ᵢ₆₄ 0i64 { not (must_wait e) } else { true };
  { out = { back = out.back, buffer = r.t, closing = out.closing }, stop = stop } }

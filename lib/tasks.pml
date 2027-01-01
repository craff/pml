// Tasks that wait for sockets, on one thread. A task that waits gives the rest of its computation to the
// scheduler, and gets the scheduler back when it starts again: it always has the current one.
include lib.bool
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.int32
include lib.int64
include lib.option
include lib.uint8
include lib.array
include lib.string
include lib.error
include lib.file
include lib.socket
include lib.poll
include lib.time
include lib.buckets
include lib.scheduler

val number_of : uint64 ⇒ side ⇒ uint64 = fun who side {
  case side { Receive → 2u64 * who | Send → 2u64 * who + 1u64 } }
val event_number : event ⇒ uint64 = fun e { number_of e.who e.side }

// What a task has: the scheduler, and the buffer of the thread. The buffer is changed in place, so [out] must be used only
// once: each function gives the next one. After a wait, the other tasks have changed the buffer. The tasks should
// end when [closing] is true.
type out = { back : back ; buffer : str ; closing : bool }
val finish : out →ꜝ ∀x:ο, x = fun out { out.back Done out.closing out.buffer }

// The functions that stop a task. [await] stops at the time [until].
type awaited = { out : out ; reason : reason }
val await : out → uint64 → side → uint64 →ꜝ awaited = fun out who side until {
  save k {
    let rest : reason → task = fun r o c b { restore k { out = { back = o, buffer = b, closing = c }, reason = r } };
    out.back Wait[{ number = number_of who side, waiter = { rest = rest, until = until } }] out.closing out.buffer } }
val fork : out → (out →ꜝ ∀x:ο, x) →ꜝ out = fun out t {
  save k {
    let first : task = fun o c b { t { back = o, buffer = b, closing = c } };
    let rest : task = fun o c b { restore k { back = o, buffer = b, closing = c } };
    out.back Fork[{ task = first, rest = rest }] out.closing out.buffer } }
val wake_closed : out → uint64 →ꜝ out = fun out who {
  save k {
    let rest : task = fun o c b { restore k { back = o, buffer = b, closing = c } };
    out.back Close[{ numbers = number_of who Receive :: number_of who Send :: [], rest = rest }] out.closing out.buffer } }

// Ask all the tasks to end: they try again what they wait for, and they can see that.
val close_all : out →ꜝ out = fun out {
  save k {
    let rest : task = fun o c b { restore k { back = o, buffer = b, closing = c } };
    out.back Retry[rest] true out.buffer } }

type stopped = { step : step ; buffer : str ; closing : bool }
val start : task → bool → str →ꜝ stopped = fun t c b { save k { t (fun s c b { restore k { step = s, buffer = b, closing = c } }) c b } }

// Wait for the system until the time [w.soon]. The result contains a number that a task waits for: then a task is ready,
// by [awaited_ready]. Or it is empty, and it is time to resume the tasks that are late.
// That this function ends when a socket is ready comes from the functions of C: see [c_expect] in lib/poll.pml.
type some_awaited⟨w:τ⟩ = ∃l, l∈(list⟨uint64⟩ | is_awaited l w ≡ true)
val delay : uint64 ⇒ uint64 ⇒ int32 = fun now until {
  if until =? never { -1i32 } else { if until ≤ now { 0i32 } else {
  let d = until - now; if d < 1000000u64 { i32_of_i64 (i64_of_u64 d) } else { 1000000i32 } } } }
val rec wait_for : ∀o, sized64⟨o⟩ ⇒ poll ⇒ ∀w∈state, fails⟨io_error⟩ →ꜝ option⟨some_awaited⟨w⟩⟩ = fun k p w fail {
  let t = now {};
  if w.soon ≤ t { None } else {
    let es = wait p (delay t w.soon) fail; let l = map event_number es;
    if is_awaited l w { some l } else { case k { 0u64 → fail { code = 0i32 } | k + 1u64 → wait_for k p w fail } } } }

// Execute all the tasks until they are finished, with at most [k] steps.
val rec run_from : ∀o, sized64⟨o⟩ ⇒ poll ⇒ state → str → bool → fails⟨io_error⟩ →ꜝ {} = fun k p w b c fail {
  case k {
    0u64     → {}
    k + 1u64 →
      case w.ready {
        t :: ready →
          let r = start t c b; run_from k p (next r.step { w with ready }) r.buffer r.closing fail
        [] →
          if is_empty w.waiting { {} } else {
            case wait_for (sized 18446744073709551615u64) p w fail {
              Some[l] → run_from k p (wake_all Number l w) b c fail
              None    → let t = now {}; run_from k p (expire t w) b c fail } } } } }
// The buffer has [size + 1] bytes.
val run : poll ⇒ uint64 ⇒ (out →ꜝ ∀x:ο, x) → fails⟨io_error⟩ →ꜝ {} = fun p size t fail {
  let first : task = fun o c b { t { back = o, buffer = b, closing = c } };
  run_from (sized 18446744073709551615u64) p (start_state first) (array_make 0u64 size 0u8) false fail }

//// Input and output /////////////////////////////////////////////////////////

// An error in a task gives the current scheduler too: the task can end with [finish out], and the other ones go on.
type task_error = { error : io_error ; out : out }
// The result of [f], or the one of [g] for an error. A function that contains [out] could be called twice, so [out] is
// given to [f].
val attempt : out → (out → fails⟨task_error⟩ →ꜝ out) → (task_error →ꜝ out) →ꜝ out = fun out f g {
  save k { f out (fun e { restore k (g e) }) } }
#if windows
val closed_error : io_error = { code = 10038i32 }
val late_error : io_error = { code = 10060i32 }
#elif linux
val closed_error : io_error = { code = 9i32 }
val late_error : io_error = { code = 110i32 }
#else
val closed_error : io_error = { code = 9i32 }
val late_error : io_error = { code = 60i32 }
#endif

// A task waits at most [patience] milliseconds for this connection, or about one second more. It waits for ever with
// [never]. It never waits after the time [before].
type connection = { poll : poll ; socket : socket ; who : uint64 ; patience : uint64 ; before : uint64 }
val new_connection : poll ⇒ socket ⇒ uint64 ⇒ fails⟨io_error⟩ →ꜝ connection = fun p s who fail {
  watch p s who fail; { poll = p, socket = s, who = who, patience = never, before = never } }

// Whole seconds, so that the scheduler looks at the time at most once each second.
val limit : uint64 ⇒ꜝ uint64 = fun patience {
  if patience =? never { never } else { ((now {} + patience) / 1000u64 + 1u64) * 1000u64 } }

// The same connection, when all that follows must end before [patience].
val hurry : connection →ꜝ connection = fun c { let l = limit c.patience; let before = min64 c.before l; { c with before } }
// The same connection, with [n] milliseconds more.
val allow : connection ⇒ uint64 ⇒ connection = fun c n {
  let before = if n < never - c.before { c.before + n } else { never }; { c with before } }

// Wait until this side of the socket is ready.
val ready : out → connection → side → fails⟨task_error⟩ →ꜝ out = fun out c side fail {
  let e = c_expect c.poll c.socket (number_of c.who side) {};
  if e <ᵢ₃₂ 0i32 { fail { error = error_of (i32_to_i64 e), out = out } } else {
  let r = await out c.who side (min64 c.before (limit c.patience));
  case r.reason {
    Came   → r.out
    Closed → fail { error = closed_error, out = r.out }
    Late   → fail { error = late_error, out = r.out } } } }

// Wait about [ms] milliseconds, or less when the tasks must end. No other task waits to send on this connection.
val pause : out → connection → uint64 →ꜝ out = fun out c ms { let r = await out c.who Send (now {} + ms); r.out }

// The tasks that wait for this connection get an error.
val close_connection : out → connection →ꜝ out = fun out c { close_socket c.socket; wake_closed out c.who }

// Read bytes in the buffer from the position [p], without waiting. [Done[0u64]] is the end of the stream.
type received = { out : out ; count : tried⟨uint64⟩ }
val receive_at : out → connection → uint64 → fails⟨task_error⟩ →ꜝ received = fun out c p fail {
  let b = out.buffer; let l = length b;
  if p ≤ l {
    let n = l - p; use end_of b p {};
    let r = c_receive c.socket b p n {}; let e = r.result; let out = { back = out.back, buffer = r.t, closing = out.closing };
    if e <ᵢ₆₄ 0i64 { if must_wait e { { out = out, count = Later } } else { fail { error = error_of e, out = out } } }
    else { { out = out, count = Done[i64_to_u64 e] } }
  } else { { out = out, count = Done[0u64] } } }

// Read at most [size] bytes in a new array: there are [count] of them, and 0 at the end of the stream.
type bytes = { bytes : str ; count : uint64 ; out : out }
val rec read_from : ∀o, sized64⟨o⟩ ⇒ out → connection → uint64 → fails⟨task_error⟩ →ꜝ bytes = fun k out c size fail {
  let t : str = array_make 0u64 (if size =? 0u64 { 0u64 } else { size - 1u64 }) 0u8;
  let n = length t; use whole_room t; let r = c_receive c.socket t 0u64 n {}; let e = r.result;
  if e <ᵢ₆₄ 0i64 {
    if must_wait e {
      let out = ready out c Receive fail;
      case k { 0u64 → fail { error = { code = 0i32 }, out = out } | k + 1u64 → read_from k out c size fail }
    } else { fail { error = error_of e, out = out } }
  } else { { bytes = r.t, count = i64_to_u64 e, out = out } } }
val read_some : out → connection → uint64 → fails⟨task_error⟩ →ꜝ bytes = fun out c size fail {
  read_from (sized 18446744073709551615u64) out c size fail }

// Send [n] bytes of [t] from the position [p].
val rec send_from : ∀o, sized64⟨o⟩ ⇒ out → connection → ∀t∈str, ∀p n∈uint64, room t p n ⇒ fails⟨task_error⟩ →ꜝ out =
  fun k out c t p n h fail {
    if n =? 0u64 { out } else {
      let e = c_send c.socket t p n {};
      if e <ᵢ₆₄ 0i64 {
        if must_wait e {
          let out = ready out c Send fail;
          case k { 0u64 → fail { error = { code = 0i32 }, out = out } | k + 1u64 → send_from k out c t p n {} fail }
        } else { fail { error = error_of e, out = out } }
      } else {
        let m = i64_to_u64 e;
        case k { 0u64 → fail { error = { code = 0i32 }, out = out }
                 | k + 1u64 → use next_room t p n m {} {}; send_from k out c t (p + m) (n - m) {} fail } } } }
val send_all : out → connection → ∀t∈str, ∀n∈uint64, n ≤ length t ⇒ fails⟨task_error⟩ →ꜝ out = fun out c t n h fail {
  use first_room t n {}; send_from (sized 18446744073709551615u64) out c t 0u64 n {} fail }

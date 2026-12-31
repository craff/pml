// Tasks that wait for sockets, on one thread. A task that waits gives the rest of its computation to the
// scheduler, and gets the scheduler back when it starts again: it always has the current one.
include lib.bool
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.int32
include lib.uint8
include lib.array
include lib.string
include lib.error
include lib.file
include lib.socket
include lib.poll
include lib.buckets
include lib.scheduler

val number_of : uint64 ⇒ side ⇒ uint64 = fun who side {
  case side { Receive → 2u64 * who | Send → 2u64 * who + 1u64 } }
val event_number : event ⇒ uint64 = fun e { number_of e.who e.side }

// The functions that stop a task. The result contains the new scheduler.
type awaited = { out : out ; closed : bool }
val await : out → uint64 → side →ꜝ awaited = fun out who side {
  save k {
    let rest : task = fun o { restore k { out = o, closed = false } };
    let closed : task = fun o { restore k { out = o, closed = true } };
    out Wait[{ number = number_of who side, waiter = { rest = rest, closed = closed } }];
    { out = out, closed = true } } }
val fork : out → task →ꜝ out = fun out t {
  save k { out Fork[{ task = t, rest = fun o { restore k o } }]; out } }
val wake_closed : out → uint64 →ꜝ out = fun out who {
  save k { out Close[{ numbers = number_of who Receive :: number_of who Send :: [], rest = fun o { restore k o } }]; out } }

val start : task →ꜝ step = fun t { save k { t (fun s { restore k s }); Done } }

// Wait for the system. The result contains a number that a task waits for: then a task is ready, by [awaited_ready].
// That this function ends when a socket is ready comes from the functions of C: see [c_expect] in lib/poll.pml.
type some_awaited⟨w:τ⟩ = ∃l, l∈(list⟨uint64⟩ | is_awaited l w ≡ true)
val rec wait_for : ∀o, sized64⟨o⟩ ⇒ poll ⇒ ∀w∈state, fails⟨io_error⟩ →ꜝ some_awaited⟨w⟩ = fun k p w fail {
  let es = wait p -1i32 fail; let l = map event_number es;
  if is_awaited l w { l } else { case k { 0u64 → fail { code = 0i32 } | k + 1u64 → wait_for k p w fail } } }

// Execute all the tasks until they are finished, with at most [k] steps.
val rec run_from : ∀o, sized64⟨o⟩ ⇒ poll ⇒ state → fails⟨io_error⟩ →ꜝ {} = fun k p w fail {
  case k {
    0u64     → {}
    k + 1u64 →
      case w.ready {
        t :: ready →
          let s = start t; run_from k p (next s { ready = ready, waiting = w.waiting }) fail
        [] →
          if is_empty w.waiting { {} } else {
          let l = wait_for (sized 18446744073709551615u64) p w fail; run_from k p (wake_all false l w) fail } } } }
val run : poll ⇒ task → fails⟨io_error⟩ →ꜝ {} = fun p t fail {
  run_from (sized 18446744073709551615u64) p { ready = t :: [], waiting = empty } fail }

//// Input and output /////////////////////////////////////////////////////////

// An error in a task gives the current scheduler too: the task can end with [out Done], and the other ones go on.
type task_error = { error : io_error ; out : out }
#if windows
val closed_error : io_error = { code = 10038i32 }
#else
val closed_error : io_error = { code = 9i32 }
#endif

type connection = { poll : poll ; socket : socket ; who : uint64 }
val new_connection : poll ⇒ socket ⇒ uint64 ⇒ fails⟨io_error⟩ →ꜝ connection = fun p s who fail {
  watch p s who fail; { poll = p, socket = s, who = who } }

// Wait until this side of the socket is ready.
val ready : out → connection → side → fails⟨task_error⟩ →ꜝ out = fun out c side fail {
  expect c.poll c.socket c.who side (fun e { fail { error = e, out = out } });
  let r = await out c.who side;
  if r.closed { fail { error = closed_error, out = r.out } } else { r.out } }

// The tasks that wait for this connection get an error.
val close_connection : out → connection →ꜝ out = fun out c { close_socket c.socket; wake_closed out c.who }

// Read at most [size] bytes: there are [count] of them, and 0 at the end of the stream. The array is new each
// time: the continuation that is saved to wait must not contain an array that C changes later.
type bytes = { buffer : str ; count : uint64 ; out : out }
val rec read_from : ∀o, sized64⟨o⟩ ⇒ out → connection → uint64 → fails⟨task_error⟩ →ꜝ bytes = fun k out c size fail {
  let t : str = array_make 0u64 (if size =? 0u64 { 0u64 } else { size - 1u64 }) 0u8;
  let n = length t; use whole_room t; let r = receive c.socket t 0u64 n {} (fun e { fail { error = e, out = out } });
  case r.count {
    Done[n] → { buffer = r.buffer, count = n, out = out }
    Later   →
      let out = ready out c Receive fail;
      case k { 0u64 → fail { error = { code = 0i32 }, out = out } | k + 1u64 → read_from k out c size fail } } }
val read_some : out → connection → uint64 → fails⟨task_error⟩ →ꜝ bytes = fun out c size fail {
  read_from (sized 18446744073709551615u64) out c size fail }

// Send [n] bytes of [t] from the position [p].
val rec send_from : ∀o, sized64⟨o⟩ ⇒ out → connection → ∀t∈str, ∀p n∈uint64, room t p n ⇒ fails⟨task_error⟩ →ꜝ out =
  fun k out c t p n h fail {
    if n =? 0u64 { out } else {
      case send c.socket t p n {} (fun e { fail { error = e, out = out } }) {
        Done[m] → case k { 0u64 → fail { error = { code = 0i32 }, out = out }
                         | k + 1u64 → use next_room t p n m {} {}; send_from k out c t (p + m) (n - m) {} fail }
        Later   →
          let out = ready out c Send fail;
          case k { 0u64 → fail { error = { code = 0i32 }, out = out } | k + 1u64 → send_from k out c t p n {} fail } } } }
val send_all : out → connection → ∀t∈str, ∀n∈uint64, n ≤ length t ⇒ fails⟨task_error⟩ →ꜝ out = fun out c t n h fail {
  use first_room t n {}; send_from (sized 18446744073709551615u64) out c t 0u64 n {} fail }

// Tasks that wait for sockets, on one thread. A task that waits gives the rest of its computation to the
// scheduler, and gets the scheduler back when it starts again: it always has the current one.
include lib.bool
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.int32
include lib.option
include lib.uint8
include lib.array
include lib.string
include lib.error
include lib.file
include lib.socket
include lib.poll

//// Tables ///////////////////////////////////////////////////////////////////

// What is known for some numbers: a tree with the bits of the numbers, the lowest one first.
type rec table⟨a⟩ = [ Empty ; Leaf of { key : uint64 ; data : a } ; Node of { even : table⟨a⟩ ; odd : table⟨a⟩ } ]
val is_even : uint64 ⇒ uint64 ⇒ bool = fun n d { u64_shr n d % 2u64 =? 0u64 }

// The table where [n] has the value [x], from the bit number [d]. There are at most [k] other ones.
val rec put : ∀a, ∀o, sized64⟨o⟩ ⇒ table⟨a⟩ ⇒ uint64 ⇒ uint64 ⇒ a ⇒ table⟨a⟩ = fun k t d n x {
  case k {
    0u64     → Leaf[{ key = n, data = x }]
    k + 1u64 →
      let a such that t : table⟨a⟩;
      let next : { even : table⟨a⟩ ; odd : table⟨a⟩ } ⇒ table⟨a⟩ = fun t {
        if is_even n d { Node[{ even = put k t.even (d + 1u64) n x, odd = t.odd }] }
        else { Node[{ even = t.even, odd = put k t.odd (d + 1u64) n x }] } };
      case t {
        Empty   → Leaf[{ key = n, data = x }]
        Leaf[l] →
          if l.key =? n { Leaf[{ key = n, data = x }] } else {
          if is_even l.key d { next { even = Leaf[l], odd = Empty } } else { next { even = Empty, odd = Leaf[l] } } }
        Node[t] → next t } } }

// The value of [n], and the table without it.
type found⟨a⟩ = { value : option⟨a⟩ ; rest : table⟨a⟩ }
val rec extract : ∀a, ∀o, sized64⟨o⟩ ⇒ table⟨a⟩ ⇒ uint64 ⇒ uint64 ⇒ found⟨a⟩ = fun k t d n {
  case t {
    Empty   → { value = none, rest = Empty }
    Leaf[l] → if l.key =? n { { value = some l.data, rest = Empty } } else { { value = none, rest = Leaf[l] } }
    Node[t] →
      case k {
        0u64     → { value = none, rest = Node[t] }
        k + 1u64 →
          if is_even n d {
            let r = extract k t.even (d + 1u64) n; { value = r.value, rest = Node[{ even = r.rest, odd = t.odd }] } }
          else {
            let r = extract k t.odd (d + 1u64) n; { value = r.value, rest = Node[{ even = t.even, odd = r.rest }] } } } } }

//// Tasks ////////////////////////////////////////////////////////////////////

// What a task says to the scheduler. [rest] is the end of the task, which gets the scheduler. For a task that waits,
// [closed] is the same end when the connection is closed by another task.
type rec step = [ Done
                ; Fork of { task : (step →ꜝ {}) →ꜝ {} ; rest : (step →ꜝ {}) →ꜝ {} }
                ; Wait of { number : uint64 ; waiter : { rest : (step →ꜝ {}) →ꜝ {} ; closed : (step →ꜝ {}) →ꜝ {} } }
                ; Close of { who : uint64 ; rest : (step →ꜝ {}) →ꜝ {} } ]
type out = step →ꜝ {}
type task = out →ꜝ {}
type waiter = { rest : task ; closed : task }

val number_of : uint64 ⇒ side ⇒ uint64 = fun who side {
  case side { Receive → 2u64 * who | Send → 2u64 * who + 1u64 } }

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
  save k { out Close[{ who = who, rest = fun o { restore k o } }]; out } }

val start : task →ꜝ step = fun t { save k { t (fun s { restore k s }); Done } }

//// Scheduler ////////////////////////////////////////////////////////////////

// Several tasks may wait for the same number. [nb] is the number of tasks that wait.
type state = { ready : list⟨task⟩ ; waiting : table⟨list⟨waiter⟩⟩ ; nb : uint64 }

val add_ready : task ⇒ state ⇒ state = fun t w { { ready = t :: w.ready, waiting = w.waiting, nb = w.nb } }
val rec resume : bool ⇒ list⟨waiter⟩ ⇒ state ⇒ state = fun closed l w {
  case l {
    []     → w
    t :: l →
      let t : task = if closed { t.closed } else { t.rest };
      let ready : list⟨task⟩ = t :: w.ready;
      resume closed l { ready = ready, waiting = w.waiting, nb = w.nb - 1u64 } } }

// The tasks that wait for this number are ready.
val wake : bool ⇒ uint64 ⇒ state ⇒ state = fun closed n w {
  let r = extract (sized 64u64) w.waiting 0u64 n;
  case r.value { None → w | Some[l] → resume closed l { ready = w.ready, waiting = r.rest, nb = w.nb } } }
val rec wake_all : list⟨event⟩ ⇒ state ⇒ state = fun es w {
  case es { [] → w | e :: es → let w = wake false (number_of e.who e.side) w; wake_all es w } }

val add_waiter : uint64 ⇒ waiter ⇒ state ⇒ state = fun n t w {
  let r = extract (sized 64u64) w.waiting 0u64 n;
  let l : list⟨waiter⟩ = case r.value { None → [] | Some[l] → l };
  { ready = w.ready, waiting = put (sized 64u64) r.rest 0u64 n (t :: l), nb = w.nb + 1u64 } }

// The state after a step of a task.
val next : step ⇒ state ⇒ state = fun s w {
  case s {
    Done     → w
    Fork[f]  → add_ready f.task (add_ready f.rest w)
    Wait[r]  → add_waiter r.number r.waiter w
    Close[c] → add_ready c.rest (wake true (number_of c.who Receive) (wake true (number_of c.who Send) w)) } }

// Execute all the tasks until they are finished, with at most [k] steps.
val rec run_from : ∀o, sized64⟨o⟩ ⇒ poll ⇒ state → fails⟨io_error⟩ →ꜝ {} = fun k p w fail {
  case k {
    0u64     → {}
    k + 1u64 →
      case w.ready {
        t :: ready →
          let s = start t; let w = next s { ready = ready, waiting = w.waiting, nb = w.nb }; run_from k p w fail
        [] →
          if w.nb =? 0u64 { {} } else { let es = wait p -1i32 fail; let w = wake_all es w; run_from k p w fail } } } }
val run : poll ⇒ task → fails⟨io_error⟩ →ꜝ {} = fun p t fail {
  run_from (sized 18446744073709551615u64) p { ready = t :: [], waiting = Empty, nb = 0u64 } fail }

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

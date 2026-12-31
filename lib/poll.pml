// Wait until some sockets are ready, for all the systems. When an operation of lib/socket.pml gives [Later],
// call [expect], then [wait]: an event says that it is time to try again.
include lib.bool
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.int32
include lib.int64
include lib.array
include lib.index
include lib.array_ops
include lib.error
include lib.file
include lib.socket

type side = [ Receive ; Send ]
// The socket is known by the number given to [watch].
type event = { who : uint64 ; side : side }
type numbers = array⟨uint64,uint64⟩
val size_of : numbers ⇒ uint64 = fun t { array_size index_u64 t }
type same_numbers⟨t:τ⟩ = ∃b, b∈(numbers | size_of b ≡ size_of t)

//// Functions of C //////////////////////////////////////////////////////////

// The event of the socket number k is 2k or 2k+1.
#if linux
extern "sys/epoll.h" type poll = int
extern "sys/epoll.h" val poll_number : ∀p∈poll, int32 = "p"
extern "sys/epoll.h errno.h" val c_new_poll : {} ⇒ꜝ poll =
  "({ int p = epoll_create1(EPOLL_CLOEXEC); p < 0 ? -errno : p; })"
extern "unistd.h" val c_close_poll : poll ⇒ꜝ int32 = close
extern "sys/epoll.h errno.h" val c_watch : ∀p∈poll, ∀s∈socket, ∀k∈uint64, {} ⇒ꜝ int32 =
  "({ struct epoll_event e;
      e.events = EPOLLIN | EPOLLOUT | EPOLLRDHUP | EPOLLET; e.data.u64 = k;
      epoll_ctl(p, EPOLL_CTL_ADD, s, &e) ? -errno : 0; })"
extern "sys/epoll.h errno.h" val c_wait :
  ∀p∈poll, ∀t∈numbers, ∀n∈uint64, ∀ms∈int32, n ≤ size_of t ⇒ꜝ { t : same_numbers⟨t⟩ ; result : count⟨n⟩ } =
  "({ struct epoll_event e[64]; int r, i; long long k = 0;
      r = epoll_wait(p, e, n / 2 < 64 ? (int)(n / 2) : 64, ms);
      for (i = 0; i < r; i++) {
        if (e[i].events & ~(unsigned)EPOLLOUT) t[k++] = 2 * e[i].data.u64;
        if (e[i].events & ~(unsigned)(EPOLLIN | EPOLLRDHUP)) t[k++] = 2 * e[i].data.u64 + 1; }
      r >= 0 ? k : errno == EINTR ? 0 : -errno; })"
#elif macos || freebsd
extern "sys/event.h" type poll = int
extern "sys/event.h" val poll_number : ∀p∈poll, int32 = "p"
extern "sys/event.h errno.h fcntl.h" val c_new_poll : {} ⇒ꜝ poll =
  "({ int p = kqueue(); p < 0 || fcntl(p, F_SETFD, FD_CLOEXEC) ? -errno : p; })"
extern "unistd.h" val c_close_poll : poll ⇒ꜝ int32 = close
extern "sys/types.h sys/event.h errno.h" val c_watch : ∀p∈poll, ∀s∈socket, ∀k∈uint64, {} ⇒ꜝ int32 =
  "({ struct kevent e[2];
      EV_SET(&e[0], (uintptr_t)s, EVFILT_READ, EV_ADD | EV_CLEAR, 0, 0, (void *)(2 * k));
      EV_SET(&e[1], (uintptr_t)s, EVFILT_WRITE, EV_ADD | EV_CLEAR, 0, 0, (void *)(2 * k + 1));
      kevent(p, e, 2, 0, 0, 0) ? -errno : 0; })"
extern "sys/types.h sys/event.h errno.h" val c_wait :
  ∀p∈poll, ∀t∈numbers, ∀n∈uint64, ∀ms∈int32, n ≤ size_of t ⇒ꜝ { t : same_numbers⟨t⟩ ; result : count⟨n⟩ } =
  "({ struct kevent e[64]; int r, i; struct timespec d = { ms / 1000, ms % 1000 * 1000000 };
      r = kevent(p, 0, 0, e, n < 64 ? (int)n : 64, ms < 0 ? 0 : &d);
      for (i = 0; i < r; i++) t[i] = (uint64_t)e[i].udata;
      r >= 0 ? r : errno == EINTR ? 0 : -errno; })"
#endif

//// Events //////////////////////////////////////////////////////////////////

val checked : int32 ⇒ fails⟨io_error⟩ →ꜝ {} = fun e fail {
  if e <ᵢ₃₂ 0i32 { fail (error_of (i32_to_i64 e)) } else { {} } }

val new_poll : fails⟨io_error⟩ →ꜝ poll = fun fail {
  let p = c_new_poll {}; let e = poll_number p; checked e fail; p }
val close_poll : poll ⇒ꜝ {} = fun p { let _ = c_close_poll p; {} }

// From now on, the events of [s] are given by [wait] with this number, until [s] is closed.
val watch : poll ⇒ socket ⇒ uint64 ⇒ fails⟨io_error⟩ →ꜝ {} = fun p s k fail {
  let e = c_watch p s k {}; checked e fail }

val event_of : uint64 ⇒ event = fun e {
  let side : side = if e % 2u64 =? 0u64 { Receive } else { Send };
  { who = e / 2u64, side = side } }
// The [k] numbers from the position [i].
val rec events_from : ∀o, sized64⟨o⟩ ⇒ numbers ⇒ uint64 ⇒ list⟨event⟩ = fun k t i {
  case k {
    0u64     → []
    k + 1u64 → if inside t i { event_of (array_get t i) :: events_from k t (i + 1u64) } else { [] } } }

// Wait for at least one event, or for [ms] milliseconds: for ever if it is negative.
val wait : poll ⇒ int32 ⇒ fails⟨io_error⟩ →ꜝ list⟨event⟩ = fun p ms fail {
  let t : numbers = array_make 0u64 127u64 0u64; let n = size_of t; use leq_refl64 n;
  let r = c_wait p t n ms {}; let c = r.result;
  if c <ᵢ₆₄ 0i64 { fail (error_of c) } else { let k = i64_to_u64 c; events_from (sized k) r.t 0u64 } }

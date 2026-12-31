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
extern "unistd.h" val c_close_poll : ∀p∈poll, {} ⇒ꜝ int32 = "close(p)"
extern "sys/epoll.h errno.h" val c_watch : ∀p∈poll, ∀s∈socket, ∀k∈uint64, {} ⇒ꜝ int32 =
  "({ struct epoll_event e;
      e.events = EPOLLIN | EPOLLOUT | EPOLLRDHUP | EPOLLET; e.data.u64 = k;
      epoll_ctl(p, EPOLL_CTL_ADD, s, &e) ? -errno : 0; })"
// The same registration again: if the socket is already ready, there is a new event. So no event can be lost
// between the operation that gives [Later] and [wait].
extern "sys/epoll.h errno.h" val c_expect : ∀p∈poll, ∀s∈socket, ∀k∈uint64, {} ⇒ꜝ int32 =
  "({ struct epoll_event e;
      e.events = EPOLLIN | EPOLLOUT | EPOLLRDHUP | EPOLLET; e.data.u64 = k / 2;
      epoll_ctl(p, EPOLL_CTL_MOD, s, &e) ? -errno : 0; })"
extern "poll.h errno.h" val c_wait : ∀p∈poll, ∀ms∈int32, {} ⇒ꜝ int32 =
  "({ struct pollfd f = { p, POLLIN, 0 }; poll(&f, 1, ms) < 0 && errno != EINTR ? -errno : 0; })"
extern "sys/epoll.h errno.h" val c_events :
  ∀p∈poll, ∀t∈numbers, ∀n∈uint64, n ≤ size_of t ⇒ꜝ { t : same_numbers⟨t⟩ ; result : count⟨n⟩ } =
  "({ struct epoll_event e[64]; int r, i; long long k = 0;
      r = epoll_wait(p, e, n / 2 < 64 ? (int)(n / 2) : 64, 0);
      for (i = 0; i < r; i++) {
        if (e[i].events & ~(unsigned)EPOLLOUT) t[k++] = 2 * e[i].data.u64;
        if (e[i].events & ~(unsigned)(EPOLLIN | EPOLLRDHUP)) t[k++] = 2 * e[i].data.u64 + 1; }
      r >= 0 ? k : errno == EINTR ? 0 : -errno; })"
#elif macos || freebsd
extern "sys/event.h" type poll = int
extern "sys/event.h" val poll_number : ∀p∈poll, int32 = "p"
extern "sys/event.h errno.h fcntl.h" val c_new_poll : {} ⇒ꜝ poll =
  "({ int p = kqueue(); p < 0 || fcntl(p, F_SETFD, FD_CLOEXEC) ? -errno : p; })"
extern "unistd.h" val c_close_poll : ∀p∈poll, {} ⇒ꜝ int32 = "close(p)"
// If the socket is already ready, there is an event: none can be lost between the operation that gives [Later]
// and [wait].
extern "sys/types.h sys/event.h errno.h" val c_expect : ∀p∈poll, ∀s∈socket, ∀k∈uint64, {} ⇒ꜝ int32 =
  "({ struct kevent e;
      EV_SET(&e, (uintptr_t)s, k % 2 ? EVFILT_WRITE : EVFILT_READ, EV_ADD | EV_ONESHOT, 0, 0, (void *)k);
      kevent(p, &e, 1, 0, 0, 0) ? -errno : 0; })"
extern "poll.h errno.h" val c_wait : ∀p∈poll, ∀ms∈int32, {} ⇒ꜝ int32 =
  "({ struct pollfd f = { p, POLLIN, 0 }; poll(&f, 1, ms) < 0 && errno != EINTR ? -errno : 0; })"
extern "sys/types.h sys/event.h errno.h" val c_events :
  ∀p∈poll, ∀t∈numbers, ∀n∈uint64, n ≤ size_of t ⇒ꜝ { t : same_numbers⟨t⟩ ; result : count⟨n⟩ } =
  "({ struct kevent e[64]; long long r; int i; struct timespec d = { 0, 0 };
      r = kevent(p, 0, 0, e, n < 64 ? (int)n : 64, &d);
      for (i = 0; i < r; i++) t[i] = (uint64_t)e[i].udata;
      r >= 0 ? r : errno == EINTR ? 0 : -errno; })"
#else
// The completion port, and a handle on the driver of the sockets. An operation of this driver ends when a socket
// is ready: libuv, mio and wepoll do the same. Its block of memory contains the number of the event.
extern "winsock2.h" type poll = "HANDLE *"
extern "winsock2.h" val poll_number : ∀p∈poll, int32 = "p ? 0 : -8"
extern "winsock2.h winternl.h stdlib.h" val c_new_poll : {} ⇒ꜝ poll =
  "({ static WCHAR name[] = L\"\\\\Device\\\\Afd\\\\Pml\";
      UNICODE_STRING n = { sizeof name - sizeof(WCHAR), sizeof name, name };
      OBJECT_ATTRIBUTES a;
      IO_STATUS_BLOCK io;
      HANDLE *p = (HANDLE *)calloc(2, sizeof(HANDLE));
      InitializeObjectAttributes(&a, &n, 0, 0, 0);
      if (p) {
        p[0] = CreateIoCompletionPort(INVALID_HANDLE_VALUE, 0, 0, 1);
        if (!p[0] || NtCreateFile(&p[1], SYNCHRONIZE, &a, &io, 0, 0, FILE_SHARE_READ | FILE_SHARE_WRITE,
                                  FILE_OPEN, 0, 0, 0) < 0
            || !CreateIoCompletionPort(p[1], p[0], 0, 0)) {
          if (p[1]) CloseHandle(p[1]);
          if (p[0]) CloseHandle(p[0]);
          free(p); p = 0; } }
      p; })"
extern "winsock2.h stdlib.h" val c_close_poll : ∀p∈poll, {} ⇒ꜝ int32 =
  "({ CloseHandle(p[1]); CloseHandle(p[0]); free(p); 0; })"
extern "winsock2.h winternl.h mswsock.h stdlib.h stddef.h" val c_expect : ∀p∈poll, ∀s∈socket, ∀k∈uint64, {} ⇒ꜝ int32 =
  "({ struct block { IO_STATUS_BLOCK io; uint64_t k; LARGE_INTEGER time; ULONG nb, exclusive;
                     HANDLE socket; ULONG events; LONG status; } *b = (struct block *)calloc(1, sizeof *b);
      LONG r = -1; SOCKET base = s; DWORD size;
      if (b) {
        WSAIoctl(s, SIO_BASE_HANDLE, 0, 0, &base, sizeof base, &size, 0, 0);
        b->k = k; b->time.QuadPart = 0x7fffffffffffffffLL; b->nb = 1;
        b->socket = (HANDLE)base; b->events = k % 2 ? 0x134 : 0xb9;
        r = NtDeviceIoControlFile(p[1], 0, 0, b, &b->io, 0x12024, &b->time, sizeof *b - offsetof(struct block, time),
                                  &b->time, sizeof *b - offsetof(struct block, time));
        if (r < 0) free(b); }
      r < 0 ? -WSAENETDOWN : 0; })"
// The first event is put again in the port, for [c_events].
extern "winsock2.h" val c_wait : ∀p∈poll, ∀ms∈int32, {} ⇒ꜝ int32 =
  "({ OVERLAPPED_ENTRY e; ULONG nb = 0;
      if (GetQueuedCompletionStatusEx(p[0], &e, 1, &nb, ms < 0 ? INFINITE : (DWORD)ms, 0) && nb)
        PostQueuedCompletionStatus(p[0], e.dwNumberOfBytesTransferred, e.lpCompletionKey, e.lpOverlapped);
      0; })"
extern "winsock2.h winternl.h stdlib.h" val c_events :
  ∀p∈poll, ∀t∈numbers, ∀n∈uint64, n ≤ size_of t ⇒ꜝ { t : same_numbers⟨t⟩ ; result : count⟨n⟩ } =
  "({ struct block { IO_STATUS_BLOCK io; uint64_t k; LARGE_INTEGER time; ULONG nb, exclusive;
                     HANDLE socket; ULONG events; LONG status; };
      OVERLAPPED_ENTRY e[64]; ULONG nb = 0, i; long long k = 0;
      if (GetQueuedCompletionStatusEx(p[0], e, n < 64 ? (ULONG)n : 64, &nb, 0, 0))
        for (i = 0; i < nb; i++) {
          struct block *b = (struct block *)e[i].lpOverlapped;
          /* nothing for a socket that is closed */
          if (b->io.Status >= 0 && b->nb && !(b->events & 0x20)) t[k++] = b->k;
          free(b); }
      k; })"
#endif

// Only Linux needs to know a socket before the first wait.
#if macos || freebsd || windows
val c_watch : poll ⇒ socket ⇒ uint64 ⇒ {} ⇒ꜝ int32 = fun p s k u { 0i32 }
#endif

//// Events //////////////////////////////////////////////////////////////////

val checked : int32 ⇒ fails⟨io_error⟩ →ꜝ {} = fun e fail {
  if e <ᵢ₃₂ 0i32 { fail (error_of (i32_to_i64 e)) } else { {} } }

val new_poll : fails⟨io_error⟩ →ꜝ poll = fun fail {
  let p = c_new_poll {}; let e = poll_number p; checked e fail; p }
val close_poll : poll ⇒ꜝ {} = fun p { let _ = c_close_poll p {}; {} }

// To call once for each socket, before the other functions: the events of [s] have the number [k], until [s] is
// closed.
val watch : poll ⇒ socket ⇒ uint64 ⇒ fails⟨io_error⟩ →ꜝ {} = fun p s k fail {
  let e = c_watch p s k {}; checked e fail }
// To call after [Later], or after [connect] for the side [Send]. There may also be events that nobody expects.
val expect : poll ⇒ socket ⇒ uint64 ⇒ side ⇒ fails⟨io_error⟩ →ꜝ {} = fun p s k side fail {
  let n : uint64 = case side { Receive → 2u64 * k | Send → 2u64 * k + 1u64 };
  let e = c_expect p s n {}; checked e fail }

val event_of : uint64 ⇒ event = fun e {
  let side : side = if e % 2u64 =? 0u64 { Receive } else { Send };
  { who = e / 2u64, side = side } }
// The [k] numbers from the position [i].
val rec events_from : ∀o, sized64⟨o⟩ ⇒ numbers ⇒ uint64 ⇒ list⟨event⟩ = fun k t i {
  case k {
    0u64     → []
    k + 1u64 → if inside t i { event_of (array_get t i) :: events_from k t (i + 1u64) } else { [] } } }

// Wait for at least one event, or for [ms] milliseconds: for ever if it is negative.
val rec wait_from : ∀o, sized64⟨o⟩ ⇒ poll ⇒ int32 ⇒ fails⟨io_error⟩ →ꜝ list⟨event⟩ = fun k p ms fail {
  let e = c_wait p ms {}; checked e fail;
  let t : numbers = array_make 0u64 127u64 0u64; let n = size_of t; use leq_refl64 n;
  let r = c_events p t n {}; let c = r.result;
  if c <ᵢ₆₄ 0i64 { fail (error_of c) } else {
    let m = i64_to_u64 c;
    // nothing after a signal, or for a socket that is closed
    if m =? 0u64 {
      case k { 0u64 → [] | k + 1u64 → if ms <ᵢ₃₂ 0i32 { wait_from k p ms fail } else { [] } } }
    else { events_from (sized m) r.t 0u64 } } }
val wait : poll ⇒ int32 ⇒ fails⟨io_error⟩ →ꜝ list⟨event⟩ = fun p ms fail {
  wait_from (sized 18446744073709551615u64) p ms fail }

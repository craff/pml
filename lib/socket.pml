// TCP sockets that never wait, for all the systems. An operation that can not be done now gives [Later]:
// lib/poll.pml says when to try again.
include lib.bool
include lib.uint64
include lib.int32
include lib.int64
include lib.uint8
include lib.uint16
include lib.uint32
include lib.array
include lib.string
include lib.error
include lib.file

// For the version 4 of IP: 127.0.0.1 is the number [localhost].
type address = { ip : uint32 ; port : uint16 }
val localhost : uint32 = 2130706433u32
val any_ip : uint32 = 0u32

type tried⟨a⟩ = [ Later ; Done of a ]

//// Functions of C //////////////////////////////////////////////////////////

// The results that are negative are the opposite of the number of an error.
#if windows
extern "winsock2.h" type socket = SOCKET
extern "winsock2.h" val socket_number : ∀s∈socket, int64 = "(long long)s"

extern "winsock2.h" val c_listen : ∀ip∈uint32, ∀port∈uint16, {} ⇒ꜝ socket =
  "({ WSADATA d; int e = WSAStartup(MAKEWORD(2, 2), &d);
      SOCKET s = e ? INVALID_SOCKET : socket(AF_INET, SOCK_STREAM, 0);
      u_long one = 1;
      struct sockaddr_in a = {0};
      a.sin_family = AF_INET; a.sin_port = htons(port); a.sin_addr.s_addr = htonl(ip);
      if (s == INVALID_SOCKET || ioctlsocket(s, (long)FIONBIO, &one)
          || bind(s, (struct sockaddr *)&a, sizeof a) || listen(s, SOMAXCONN)) {
        e = WSAGetLastError(); if (s != INVALID_SOCKET) closesocket(s); s = (SOCKET)(0LL - e); }
      s; })"

extern "winsock2.h" val c_connect : ∀ip∈uint32, ∀port∈uint16, {} ⇒ꜝ socket =
  "({ WSADATA d; int e = WSAStartup(MAKEWORD(2, 2), &d);
      SOCKET s = e ? INVALID_SOCKET : socket(AF_INET, SOCK_STREAM, 0);
      u_long one = 1; char yes = 1;
      struct sockaddr_in a = {0};
      a.sin_family = AF_INET; a.sin_port = htons(port); a.sin_addr.s_addr = htonl(ip);
      if (s == INVALID_SOCKET || ioctlsocket(s, (long)FIONBIO, &one)
          || setsockopt(s, IPPROTO_TCP, TCP_NODELAY, &yes, sizeof yes)
          || (connect(s, (struct sockaddr *)&a, sizeof a) && WSAGetLastError() != WSAEWOULDBLOCK)) {
        e = WSAGetLastError(); if (s != INVALID_SOCKET) closesocket(s); s = (SOCKET)(0LL - e); }
      s; })"

extern "winsock2.h" val c_accept : ∀l∈socket, {} ⇒ꜝ socket =
  "({ u_long one = 1; char yes = 1;
      SOCKET s = accept(l, 0, 0);
      if (s == INVALID_SOCKET || ioctlsocket(s, (long)FIONBIO, &one)
          || setsockopt(s, IPPROTO_TCP, TCP_NODELAY, &yes, sizeof yes)) {
        int e = WSAGetLastError(); if (s != INVALID_SOCKET) closesocket(s); s = (SOCKET)(0LL - e); }
      s; })"

extern "winsock2.h" val c_port : ∀s∈socket, {} ⇒ꜝ int32 =
  "({ struct sockaddr_in a = {0}; int n = sizeof a;
      getsockname(s, (struct sockaddr *)&a, &n) ? -WSAGetLastError() : (int)ntohs(a.sin_port); })"
extern "winsock2.h" val c_error_of : ∀s∈socket, {} ⇒ꜝ int32 =
  "({ int e = 0, n = sizeof e; getsockopt(s, SOL_SOCKET, SO_ERROR, (char *)&e, &n) ? -WSAGetLastError() : -e; })"

extern "winsock2.h" val c_receive :
  ∀s∈socket, ∀t∈str, ∀p n∈uint64, room t p n ⇒ꜝ { t : same_length⟨t⟩ ; result : count⟨n⟩ } =
  "({ long long r = recv(s, t + p, (int)(n < 0x40000000 ? n : 0x40000000), 0); r < 0 ? 0LL - WSAGetLastError() : r; })"
extern "winsock2.h" val c_send : ∀s∈socket, ∀t∈str, ∀p n∈uint64, room t p n ⇒ꜝ count⟨n⟩ =
  "({ long long r = send(s, t + p, (int)(n < 0x40000000 ? n : 0x40000000), 0); r < 0 ? 0LL - WSAGetLastError() : r; })"
extern "winsock2.h" val c_end_sending : ∀s∈socket, {} ⇒ꜝ int32 = "shutdown(s, SD_SEND)"
extern "winsock2.h" val c_close_socket : ∀s∈socket, {} ⇒ꜝ int32 = "closesocket(s)"

extern "winsock2.h" val c_must_wait : ∀e∈int64, int32 = "e == -WSAEWOULDBLOCK ? 1 : 0"
#else
extern "sys/socket.h" type socket = int
extern "sys/socket.h" val socket_number : ∀s∈socket, int64 = "s + 0LL"

extern "sys/socket.h netinet/in.h fcntl.h unistd.h errno.h" val c_listen : ∀ip∈uint32, ∀port∈uint16, {} ⇒ꜝ socket =
  "({ int one = 1, s = socket(AF_INET, SOCK_STREAM, 0);
      struct sockaddr_in a = {0};
      a.sin_family = AF_INET; a.sin_port = htons(port); a.sin_addr.s_addr = htonl(ip);
      if (s < 0 || fcntl(s, F_SETFD, FD_CLOEXEC) || fcntl(s, F_SETFL, O_NONBLOCK)
          || setsockopt(s, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one)
          || bind(s, (struct sockaddr *)&a, sizeof a) || listen(s, SOMAXCONN)) {
        int e = errno; if (s >= 0) close(s); s = -e; }
      s; })"

extern "sys/socket.h netinet/in.h netinet/tcp.h fcntl.h unistd.h errno.h" val c_connect :
  ∀ip∈uint32, ∀port∈uint16, {} ⇒ꜝ socket =
  "({ int one = 1, s = socket(AF_INET, SOCK_STREAM, 0);
      struct sockaddr_in a = {0};
      a.sin_family = AF_INET; a.sin_port = htons(port); a.sin_addr.s_addr = htonl(ip);
      if (s < 0 || fcntl(s, F_SETFD, FD_CLOEXEC) || fcntl(s, F_SETFL, O_NONBLOCK)
          || setsockopt(s, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one)
          || (connect(s, (struct sockaddr *)&a, sizeof a) && errno != EINPROGRESS)) {
        int e = errno; if (s >= 0) close(s); s = -e; }
      s; })"

extern "sys/socket.h netinet/in.h netinet/tcp.h fcntl.h unistd.h errno.h" val c_accept : ∀l∈socket, {} ⇒ꜝ socket =
  "({ int one = 1, s = accept(l, 0, 0);
      if (s < 0 || fcntl(s, F_SETFD, FD_CLOEXEC) || fcntl(s, F_SETFL, O_NONBLOCK)
          || setsockopt(s, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one)) {
        int e = errno; if (s >= 0) close(s); s = -e; }
      s; })"

extern "sys/socket.h netinet/in.h errno.h" val c_port : ∀s∈socket, {} ⇒ꜝ int32 =
  "({ struct sockaddr_in a = {0}; socklen_t n = sizeof a;
      getsockname(s, (struct sockaddr *)&a, &n) ? -errno : (int)ntohs(a.sin_port); })"
// The error of a connection that is finished.
extern "sys/socket.h errno.h" val c_error_of : ∀s∈socket, {} ⇒ꜝ int32 =
  "({ int e = 0; socklen_t n = sizeof e; getsockopt(s, SOL_SOCKET, SO_ERROR, &e, &n) ? -errno : -e; })"

extern "sys/socket.h errno.h" val c_receive :
  ∀s∈socket, ∀t∈str, ∀p n∈uint64, room t p n ⇒ꜝ { t : same_length⟨t⟩ ; result : count⟨n⟩ } =
  "({ ssize_t r = recv(s, t + p, n, 0); r < 0 ? -errno : r; })"
extern "sys/socket.h errno.h" val c_send : ∀s∈socket, ∀t∈str, ∀p n∈uint64, room t p n ⇒ꜝ count⟨n⟩ =
  "({ ssize_t r = send(s, t + p, n, MSG_NOSIGNAL); r < 0 ? -errno : r; })"
extern "sys/socket.h" val c_end_sending : ∀s∈socket, {} ⇒ꜝ int32 = "shutdown(s, SHUT_WR)"
extern "unistd.h" val c_close_socket : ∀s∈socket, {} ⇒ꜝ int32 = "close(s)"

extern "errno.h" val c_must_wait : ∀e∈int64, int32 = "e == -EAGAIN || e == -EWOULDBLOCK || e == -EINTR ? 1 : 0"
#endif

val must_wait : int64 ⇒ bool = fun e { if c_must_wait e =?ᵢ₃₂ 0i32 { false } else { true } }

//// Sockets /////////////////////////////////////////////////////////////////

val made : socket ⇒ fails⟨io_error⟩ →ꜝ socket = fun s fail {
  let n = socket_number s; if n <ᵢ₆₄ 0i64 { fail (error_of n) } else { s } }

// The system chooses the port 0: see [port_of].
val listen : address ⇒ fails⟨io_error⟩ →ꜝ socket = fun a fail { let s = c_listen a.ip a.port {}; made s fail }
val port_of : socket ⇒ fails⟨io_error⟩ →ꜝ uint16 = fun s fail {
  let n = c_port s {}; let n = i32_to_i64 n;
  if n <ᵢ₆₄ 0i64 { fail (error_of n) } else { u16_of_u64 (i64_to_u64 n) } }

// The next client of a socket given by [listen].
val accept : socket ⇒ fails⟨io_error⟩ →ꜝ tried⟨socket⟩ = fun l fail {
  let s = c_accept l {}; let n = socket_number s;
  if n <ᵢ₆₄ 0i64 { if must_wait n { Later } else { fail (error_of n) } } else { Done[s] } }

// The connection starts. It is finished when the socket can send: then [connected] must be called.
val connect : address ⇒ fails⟨io_error⟩ →ꜝ socket = fun a fail { let s = c_connect a.ip a.port {}; made s fail }
val connected : socket ⇒ fails⟨io_error⟩ →ꜝ {} = fun s fail {
  let e = c_error_of s {}; if e <ᵢ₃₂ 0i32 { fail (error_of (i32_to_i64 e)) } else { {} } }

val moved : ∀n∈uint64, count⟨n⟩ ⇒ fails⟨io_error⟩ →ꜝ tried⟨at_most⟨n⟩⟩ = fun n c fail {
  if c <ᵢ₆₄ 0i64 { if must_wait c { Later } else { fail (error_of c) } } else { Done[i64_to_u64 c] } }

// At most [n] bytes, put in [t] from the position [p]. [Done[0u64]] is the end: the other side sends no more.
val receive : ∀s∈socket, ∀t∈str, ∀p n∈uint64, room t p n
              ⇒ fails⟨io_error⟩ →ꜝ { buffer : same_length⟨t⟩ ; count : tried⟨at_most⟨n⟩⟩ } =
  fun s t p n h fail { let r = c_receive s t p n {}; let c = moved n r.result fail; { buffer = r.t, count = c } }
// The number of bytes that are sent, which may be less than [n].
val send : ∀s∈socket, ∀t∈str, ∀p n∈uint64, room t p n ⇒ fails⟨io_error⟩ →ꜝ tried⟨at_most⟨n⟩⟩ =
  fun s t p n h fail { let c = c_send s t p n {}; moved n c fail }

val end_sending : socket ⇒ꜝ {} = fun s { let _ = c_end_sending s {}; {} }
val close_socket : socket ⇒ꜝ {} = fun s { let _ = c_close_socket s {}; {} }

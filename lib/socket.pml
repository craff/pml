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

// The 128 bits of an address of the version 6 of IP. The ones of the version 4 are ::ffff:a.b.c.d.
type ip = { high : uint64 ; low : uint64 }
type address = { ip : ip ; port : uint16 }
val ipv4 : uint8 ⇒ uint8 ⇒ uint8 ⇒ uint8 ⇒ ip = fun a b c d {
  let n = ((u8_to_u64 a * 256u64 + u8_to_u64 b) * 256u64 + u8_to_u64 c) * 256u64 + u8_to_u64 d;
  { high = 0u64, low = 281470681743360u64 + n } }
val localhost : ip = ipv4 127u8 0u8 0u8 1u8
val localhost6 : ip = { high = 0u64, low = 1u64 }
// To listen on all the addresses of the machine: the ones of the version 4, or all.
val any_ip : ip = ipv4 0u8 0u8 0u8 0u8
val any_ip6 : ip = { high = 0u64, low = 0u64 }

type tried⟨a⟩ = [ Later ; Done of a ]

//// Functions of C //////////////////////////////////////////////////////////

// The results that are negative are the opposite of the number of an error.
#if windows
extern "winsock2.h" type socket = SOCKET
extern "winsock2.h" val socket_number : ∀s∈socket, int64 = "(long long)s"

// Listen if [server] is not 0, connect otherwise.
extern "winsock2.h ws2tcpip.h stdint.h" val c_start :
  ∀high low∈uint64, ∀port∈uint16, ∀server∈int32, {} ⇒ꜝ socket =
  "({ WSADATA d; int v4 = !high && low >> 32 == 0xffff, e = WSAStartup(MAKEWORD(2, 2), &d);
      SOCKET s = e ? INVALID_SOCKET : socket(v4 ? AF_INET : AF_INET6, SOCK_STREAM, 0);
      u_long one = 1; char yes = 1, no[4] = {0};
      union { struct sockaddr_in v4; struct sockaddr_in6 v6; } a = {0};
      if (v4) { a.v4.sin_family = AF_INET; a.v4.sin_port = htons(port); a.v4.sin_addr.s_addr = htonl((uint32_t)low); }
      else {
        a.v6.sin6_family = AF_INET6; a.v6.sin6_port = htons(port);
        for (int i = 0; i < 16; i++) a.v6.sin6_addr.s6_addr[i] = (uint8_t)((i < 8 ? high : low) >> (56 - 8 * (i % 8))); }
      struct sockaddr *p = (struct sockaddr *)&a; int size = v4 ? sizeof a.v4 : sizeof a.v6;
      if (s == INVALID_SOCKET || ioctlsocket(s, (long)FIONBIO, &one)
          || (server ? (!v4 && setsockopt(s, IPPROTO_IPV6, IPV6_V6ONLY, no, sizeof no))
                       || bind(s, p, size) || listen(s, SOMAXCONN)
                     : setsockopt(s, IPPROTO_TCP, TCP_NODELAY, &yes, sizeof yes)
                       || (connect(s, p, size) && WSAGetLastError() != WSAEWOULDBLOCK))) {
        e = WSAGetLastError(); if (s != INVALID_SOCKET) closesocket(s); s = (SOCKET)(0LL - e); }
      s; })"

extern "winsock2.h" val c_accept : ∀l∈socket, {} ⇒ꜝ socket =
  "({ u_long one = 1; char yes = 1;
      SOCKET s = accept(l, 0, 0);
      if (s == INVALID_SOCKET || ioctlsocket(s, (long)FIONBIO, &one)
          || setsockopt(s, IPPROTO_TCP, TCP_NODELAY, &yes, sizeof yes)) {
        int e = WSAGetLastError(); if (s != INVALID_SOCKET) closesocket(s); s = (SOCKET)(0LL - e); }
      s; })"

extern "winsock2.h ws2tcpip.h" val c_port : ∀s∈socket, {} ⇒ꜝ int32 =
  "({ struct sockaddr_in6 a = {0}; int n = sizeof a;
      getsockname(s, (struct sockaddr *)&a, &n) ? -WSAGetLastError() : (int)ntohs(a.sin6_port); })"
extern "winsock2.h" val c_error_of : ∀s∈socket, {} ⇒ꜝ int32 =
  "({ int e = 0, n = sizeof e; getsockopt(s, SOL_SOCKET, SO_ERROR, (char *)&e, &n) ? -WSAGetLastError() : -e; })"

extern "winsock2.h" val c_receive :
  ∀s∈socket, ∀t∈str, ∀p n∈uint64, room t p n ⇒ꜝ { t : same_length⟨t⟩ ; result : count⟨n⟩ } =
  "({ long long r = recv(s, t + p, (int)(n < 0x40000000 ? n : 0x40000000), 0); r < 0 ? 0LL - WSAGetLastError() : r; })"
extern "winsock2.h" val c_send : ∀s∈socket, ∀t∈str, ∀p n∈uint64, room t p n ⇒ꜝ count⟨n⟩ =
  "({ long long r = send(s, t + p, (int)(n < 0x40000000 ? n : 0x40000000), 0); r < 0 ? 0LL - WSAGetLastError() : r; })"
extern "winsock2.h" val c_end_sending : ∀s∈socket, {} ⇒ꜝ int32 = "shutdown(s, SD_SEND)"
extern "winsock2.h" val c_end_listening : ∀s∈socket, {} ⇒ꜝ int32 = "0"
extern "winsock2.h" val c_close_socket : ∀s∈socket, {} ⇒ꜝ int32 = "closesocket(s)"

extern "winsock2.h" val c_must_wait : ∀e∈int64, int32 = "e == -WSAEWOULDBLOCK ? 1 : 0"
#else
extern "sys/socket.h" type socket = int
extern "sys/socket.h" val socket_number : ∀s∈socket, int64 = "s + 0LL"

extern "sys/socket.h netinet/in.h netinet/tcp.h stdint.h fcntl.h unistd.h errno.h signal.h" val c_start :
  ∀high low∈uint64, ∀port∈uint16, ∀server∈int32, {} ⇒ꜝ socket =
  "({ if (server) signal(SIGPIPE, SIG_IGN);   /* for sendfile, when the client is gone */
      int v4 = !high && low >> 32 == 0xffff, one = 1, no = 0, s = socket(v4 ? AF_INET : AF_INET6, SOCK_STREAM, 0);
      union { struct sockaddr_in v4; struct sockaddr_in6 v6; } a = {0};
      if (v4) { a.v4.sin_family = AF_INET; a.v4.sin_port = htons(port); a.v4.sin_addr.s_addr = htonl((uint32_t)low); }
      else {
        a.v6.sin6_family = AF_INET6; a.v6.sin6_port = htons(port);
        for (int i = 0; i < 16; i++) a.v6.sin6_addr.s6_addr[i] = (uint8_t)((i < 8 ? high : low) >> (56 - 8 * (i % 8))); }
      struct sockaddr *p = (struct sockaddr *)&a; socklen_t size = v4 ? sizeof a.v4 : sizeof a.v6;
      if (s < 0 || fcntl(s, F_SETFD, FD_CLOEXEC) || fcntl(s, F_SETFL, O_NONBLOCK)
          || (server ? setsockopt(s, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one)
                       || (!v4 && setsockopt(s, IPPROTO_IPV6, IPV6_V6ONLY, &no, sizeof no))
                       || bind(s, p, size) || listen(s, SOMAXCONN)
                     : setsockopt(s, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one)
                       || (connect(s, p, size) && errno != EINPROGRESS))) {
        int e = errno; if (s >= 0) close(s); s = -e; }
      s; })"

extern "sys/socket.h netinet/in.h netinet/tcp.h fcntl.h unistd.h errno.h" val c_accept : ∀l∈socket, {} ⇒ꜝ socket =
  "({ int one = 1, s = accept(l, 0, 0);
      if (s < 0 || fcntl(s, F_SETFD, FD_CLOEXEC) || fcntl(s, F_SETFL, O_NONBLOCK)
          || setsockopt(s, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one)) {
        int e = errno; if (s >= 0) close(s); s = -e; }
      s; })"

extern "sys/socket.h netinet/in.h errno.h" val c_port : ∀s∈socket, {} ⇒ꜝ int32 =
  "({ struct sockaddr_in6 a = {0}; socklen_t n = sizeof a;
      getsockname(s, (struct sockaddr *)&a, &n) ? -errno : (int)ntohs(a.sin6_port); })"
// The error of a connection that is finished.
extern "sys/socket.h errno.h" val c_error_of : ∀s∈socket, {} ⇒ꜝ int32 =
  "({ int e = 0; socklen_t n = sizeof e; getsockopt(s, SOL_SOCKET, SO_ERROR, &e, &n) ? -errno : -e; })"

extern "sys/socket.h errno.h" val c_receive :
  ∀s∈socket, ∀t∈str, ∀p n∈uint64, room t p n ⇒ꜝ { t : same_length⟨t⟩ ; result : count⟨n⟩ } =
  "({ ssize_t r = recv(s, t + p, n, 0); r < 0 ? -errno : r; })"
extern "sys/socket.h errno.h" val c_send : ∀s∈socket, ∀t∈str, ∀p n∈uint64, room t p n ⇒ꜝ count⟨n⟩ =
  "({ ssize_t r = send(s, t + p, n, MSG_NOSIGNAL); r < 0 ? -errno : r; })"
extern "sys/socket.h" val c_end_sending : ∀s∈socket, {} ⇒ꜝ int32 = "shutdown(s, SHUT_WR)"
extern "sys/socket.h" val c_end_listening : ∀s∈socket, {} ⇒ꜝ int32 = "shutdown(s, SHUT_RD)"
extern "unistd.h" val c_close_socket : ∀s∈socket, {} ⇒ꜝ int32 = "close(s)"

extern "errno.h" val c_must_wait : ∀e∈int64, int32 = "e == -EAGAIN || e == -EWOULDBLOCK || e == -EINTR ? 1 : 0"
#endif

// Send at most [n] bytes of the file [f] from the position [p]: the system does not copy them in the program.
#if linux
// The same as [c_send], when a file follows: the system waits for it to fill the packet.
extern "sys/socket.h errno.h" val c_send_before : ∀s∈socket, ∀t∈str, ∀p n∈uint64, room t p n ⇒ꜝ count⟨n⟩ =
  "({ ssize_t r = send(s, t + p, n, MSG_NOSIGNAL | MSG_MORE); r < 0 ? -errno : r; })"
extern "sys/sendfile.h sys/socket.h errno.h" val c_send_file : ∀s∈socket, ∀f∈fd, ∀p n∈uint64, {} ⇒ꜝ count⟨n⟩ =
  "({ off_t o = (off_t)p; ssize_t r = sendfile(s, f, &o, n < 0x40000000 ? n : 0x40000000); r < 0 ? -errno : r; })"
#endif

val must_wait : int64 ⇒ bool = fun e { if c_must_wait e =?ᵢ₃₂ 0i32 { false } else { true } }

//// Sockets /////////////////////////////////////////////////////////////////

val made : socket ⇒ fails⟨io_error⟩ →ꜝ socket = fun s fail {
  let n = socket_number s; if n <ᵢ₆₄ 0i64 { fail (error_of n) } else { s } }

// The system chooses the port 0: see [port_of].
val listen : address ⇒ fails⟨io_error⟩ →ꜝ socket = fun a fail { let s = c_start a.ip.high a.ip.low a.port 1i32 {}; made s fail }
val port_of : socket ⇒ fails⟨io_error⟩ →ꜝ uint16 = fun s fail {
  let n = c_port s {}; let n = i32_to_i64 n;
  if n <ᵢ₆₄ 0i64 { fail (error_of n) } else { u16_of_u64 (i64_to_u64 n) } }

// Is an error of [accept] a lack of descriptors or of memory? Then the client still waits, and it is useless to try at once.
#if windows
extern "winsock2.h" val c_is_full : ∀e∈int32, int32 = "e == WSAEMFILE || e == WSAENOBUFS ? 1 : 0"
#else
extern "errno.h" val c_is_full : ∀e∈int32, int32 = "e == EMFILE || e == ENFILE || e == ENOBUFS || e == ENOMEM ? 1 : 0"
#endif
val is_full : io_error ⇒ bool = fun e { if c_is_full e.code =?ᵢ₃₂ 0i32 { false } else { true } }

// The next client of a socket given by [listen].
val accept : socket ⇒ fails⟨io_error⟩ →ꜝ tried⟨socket⟩ = fun l fail {
  let s = c_accept l {}; let n = socket_number s;
  if n <ᵢ₆₄ 0i64 { if must_wait n { Later } else { fail (error_of n) } } else { Done[s] } }

// The connection starts. It is finished when the socket can send: then [connected] must be called.
val connect : address ⇒ fails⟨io_error⟩ →ꜝ socket = fun a fail { let s = c_start a.ip.high a.ip.low a.port 0i32 {}; made s fail }
// A program of the same machine, which has given the name of a file to its socket. Not on Windows.
#if windows
extern "winsock2.h" val c_start_local : ∀s∈c_string, {} ⇒ꜝ socket = "(SOCKET)-WSAEAFNOSUPPORT"
#else
extern "sys/socket.h sys/un.h fcntl.h unistd.h errno.h string.h" val c_start_local : ∀s∈c_string, {} ⇒ꜝ socket =
  "({ struct sockaddr_un a = {0}; int r = socket(AF_UNIX, SOCK_STREAM, 0); a.sun_family = AF_UNIX;
      size_t n = strlen(s); if (n < sizeof a.sun_path) memcpy(a.sun_path, s, n + 1);
      if (r >= 0 && (n >= sizeof a.sun_path || fcntl(r, F_SETFD, FD_CLOEXEC) || fcntl(r, F_SETFL, O_NONBLOCK)
                     || (connect(r, (struct sockaddr *)&a, sizeof a) && errno != EINPROGRESS))) {
        int e = n >= sizeof a.sun_path ? ENAMETOOLONG : errno; close(r); errno = e; r = -1; }
      r < 0 ? -errno : r; })"
#endif
val connect_local : str ⇒ fails⟨io_error⟩ →ꜝ socket = fun name fail { let s = c_start_local (to_c name) {}; made s fail }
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
// On Linux, the new clients are refused, even if other threads still have the socket. The other systems wait until it is closed.
val end_listening : socket ⇒ꜝ {} = fun s { let _ = c_end_listening s {}; {} }
val close_socket : socket ⇒ꜝ {} = fun s { let _ = c_close_socket s {}; {} }

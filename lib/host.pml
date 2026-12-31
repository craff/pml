// The addresses of a machine, from its name.
include lib.bool
include lib.uint64
include lib.uint64_rec
include lib.uint8
include lib.uint16
include lib.uint32
include lib.int32
include lib.int64
include lib.list
include lib.array
include lib.string
include lib.error
include lib.file
include lib.socket

// A question to the system: the addresses that were found, then the name.
#if windows
extern "winsock2.h ws2tcpip.h stdlib.h string.h" type question = "char *"
extern "winsock2.h ws2tcpip.h stdlib.h string.h" val c_question : ∀s∈c_string, {} ⇒ꜝ question =
  "({ char *q = (char *)calloc(1, sizeof(void *) + strlen(s) + 1); if (q) strcpy(q + sizeof(void *), s); q; })"
extern "winsock2.h ws2tcpip.h stdlib.h string.h" val c_ask : ∀q∈question, {} ⇒ꜝ int32 =
  "({ WSADATA d; struct addrinfo h = {0}; h.ai_socktype = SOCK_STREAM;
      int e = !q ? WSA_NOT_ENOUGH_MEMORY : WSAStartup(MAKEWORD(2, 2), &d);
      if (!e) e = getaddrinfo(q + sizeof(void *), 0, &h, (struct addrinfo **)q);
      e == WSAHOST_NOT_FOUND || e == WSANO_DATA ? 0 : e; })"
// The number of addresses, and the two halves of the address number [i].
extern "winsock2.h ws2tcpip.h stdint.h" val c_count : ∀q∈question, {} ⇒ꜝ uint64 =
  "({ uint64_t n = 0; for (struct addrinfo *l = *(struct addrinfo **)q; l; l = l->ai_next) n++; n; })"
extern "winsock2.h ws2tcpip.h stdint.h string.h" val c_half : ∀q∈question, ∀i∈uint64, ∀second∈int32, {} ⇒ꜝ uint64 =
  "({ struct addrinfo *l = *(struct addrinfo **)q; while (i--) l = l->ai_next;
      unsigned char b[16] = {0}; uint64_t r = 0;
      if (l->ai_family == AF_INET6) memcpy(b, &((struct sockaddr_in6 *)l->ai_addr)->sin6_addr, 16);
      else { b[10] = b[11] = 255; memcpy(b + 12, &((struct sockaddr_in *)l->ai_addr)->sin_addr, 4); }
      for (int k = 0; k < 8; k++) r = r << 8 | b[8 * second + k];
      r; })"
extern "winsock2.h ws2tcpip.h stdint.h stdlib.h" val c_forget : ∀q∈question, {} ⇒ꜝ int32 =
  "({ if (q && *(struct addrinfo **)q) freeaddrinfo(*(struct addrinfo **)q); free(q); 0; })"
#else
extern "sys/socket.h netinet/in.h netdb.h stdlib.h string.h" type question = "char *"
extern "sys/socket.h netinet/in.h netdb.h stdlib.h string.h" val c_question : ∀s∈c_string, {} ⇒ꜝ question =
  "({ char *q = (char *)calloc(1, sizeof(void *) + strlen(s) + 1); if (q) strcpy(q + sizeof(void *), s); q; })"
extern "sys/socket.h netinet/in.h netdb.h errno.h" val c_ask : ∀q∈question, {} ⇒ꜝ int32 =
  "({ struct addrinfo h = {0}; h.ai_socktype = SOCK_STREAM;
      int e = q ? getaddrinfo(q + sizeof(void *), 0, &h, (struct addrinfo **)q) : EAI_MEMORY;
      !e || e == EAI_NONAME ? 0 : e == EAI_SYSTEM ? errno : e == EAI_AGAIN ? EAGAIN : e == EAI_MEMORY ? ENOMEM : EINVAL; })"
// The number of addresses, and the two halves of the address number [i].
extern "sys/socket.h netinet/in.h netdb.h stdint.h" val c_count : ∀q∈question, {} ⇒ꜝ uint64 =
  "({ uint64_t n = 0; for (struct addrinfo *l = *(struct addrinfo **)q; l; l = l->ai_next) n++; n; })"
extern "sys/socket.h netinet/in.h netdb.h stdint.h string.h" val c_half : ∀q∈question, ∀i∈uint64, ∀second∈int32, {} ⇒ꜝ uint64 =
  "({ struct addrinfo *l = *(struct addrinfo **)q; while (i--) l = l->ai_next;
      unsigned char b[16] = {0}; uint64_t r = 0;
      if (l->ai_family == AF_INET6) memcpy(b, &((struct sockaddr_in6 *)l->ai_addr)->sin6_addr, 16);
      else { b[10] = b[11] = 255; memcpy(b + 12, &((struct sockaddr_in *)l->ai_addr)->sin_addr, 4); }
      for (int k = 0; k < 8; k++) r = r << 8 | b[8 * second + k];
      r; })"
extern "sys/socket.h netinet/in.h netdb.h stdint.h stdlib.h" val c_forget : ∀q∈question, {} ⇒ꜝ int32 =
  "({ if (q && *(struct addrinfo **)q) freeaddrinfo(*(struct addrinfo **)q); free(q); 0; })"
#endif

val rec addresses_from : ∀o, sized64⟨o⟩ ⇒ question ⇒ uint64 ⇒ꜝ list⟨ip⟩ = fun k q i {
  case k {
    0u64     → []
    k + 1u64 →
      let high = c_half q i 0i32 {}; let low = c_half q i 1i32 {}; let l = addresses_from k q (i + 1u64);
      { high = high, low = low } :: l } }

// The addresses of "localhost", "::1" or "ocaml.org", in the order in which they must be tried. There is none if
// the machine is unknown. This may take several seconds, and the other tasks of this thread do not run.
val addresses_of : str ⇒ fails⟨io_error⟩ →ꜝ list⟨ip⟩ = fun name fail {
  let q = c_question (to_c name) {}; let e = c_ask q {};
  if e =?ᵢ₃₂ 0i32 {
    let n = c_count q {}; let l = addresses_from (sized n) q 0u64; let _ = c_forget q {}; l
  } else { let _ = c_forget q {}; fail { code = e } } }

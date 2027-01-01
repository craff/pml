// A window of Wayland, without any library: messages in bytes on a socket.
include lib.bool
include lib.option
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.uint8
include lib.int32
include lib.int64
include lib.array
include lib.string
include lib.chars
include lib.error
include lib.file
include lib.environment
include lib.socket
include lib.poll
include lib.scheduler
include lib.tasks
include lib.event
include lib.wire
include lib.picture

// Send [n] bytes of [s] with a file that contains [t]: the server reads the picture there. The number of bytes that are sent, or
// the opposite of the number of an error.
#if windows
extern "winsock2.h" val c_send_with_file : ∀c∈socket, ∀s t∈str, ∀n m∈uint64, n ≤ length s ⇒ m ≤ length t ⇒ꜝ int64 = "-WSAEAFNOSUPPORT"
#elif linux
extern "sys/socket.h sys/mman.h sys/uio.h unistd.h errno.h string.h" val c_send_with_file :
  ∀c∈socket, ∀s t∈str, ∀n m∈uint64, n ≤ length s ⇒ m ≤ length t ⇒ꜝ int64 =
  "({ int memfd_create(const char *, unsigned); int f = memfd_create(\"pml\", 1), e = f < 0 ? errno : 0; long long r = -1;
      for (size_t i = 0; !e && i < m;) { ssize_t k = write(f, t + i, m - i); if (k < 0) e = errno; else i += (size_t)k; }
      union { struct cmsghdr h; char b[CMSG_SPACE(sizeof(int))]; } u; memset(&u, 0, sizeof u);
      struct iovec v = { (void *)s, n }; struct msghdr h = {0};
      h.msg_iov = &v; h.msg_iovlen = 1; h.msg_control = u.b; h.msg_controllen = sizeof u.b;
      u.h.cmsg_level = SOL_SOCKET; u.h.cmsg_type = SCM_RIGHTS; u.h.cmsg_len = CMSG_LEN(sizeof(int)); memcpy(CMSG_DATA(&u.h), &f, sizeof(int));
      if (!e) { r = sendmsg(c, &h, MSG_NOSIGNAL); if (r < 0) e = errno; }
      if (f >= 0) close(f);
      e ? -(long long)e : r; })"
#else
extern "sys/socket.h sys/uio.h unistd.h stdlib.h errno.h string.h" val c_send_with_file :
  ∀c∈socket, ∀s t∈str, ∀n m∈uint64, n ≤ length s ⇒ m ≤ length t ⇒ꜝ int64 =
  "({ char name[] = \"/tmp/pmlXXXXXX\"; int f = mkstemp(name), e = f < 0 ? errno : 0; long long r = -1; if (f >= 0) unlink(name);
      for (size_t i = 0; !e && i < m;) { ssize_t k = write(f, t + i, m - i); if (k < 0) e = errno; else i += (size_t)k; }
      union { struct cmsghdr h; char b[CMSG_SPACE(sizeof(int))]; } u; memset(&u, 0, sizeof u);
      struct iovec v = { (void *)s, n }; struct msghdr h = {0};
      h.msg_iov = &v; h.msg_iovlen = 1; h.msg_control = u.b; h.msg_controllen = sizeof u.b;
      u.h.cmsg_level = SOL_SOCKET; u.h.cmsg_type = SCM_RIGHTS; u.h.cmsg_len = CMSG_LEN(sizeof(int)); memcpy(CMSG_DATA(&u.h), &f, sizeof(int));
      if (!e) { r = sendmsg(c, &h, 0); if (r < 0) e = errno; }
      if (f >= 0) close(f);
      e ? -(long long)e : r; })"
#endif

// The size in the message is computed from its parts.
val message : uint64 ⇒ uint64 ⇒ list⟨part⟩ ⇒ str = fun object code l {
  let body = pack l; concat (pack (W[object] :: H[code] :: H[length body + 8u64] :: []) :: body :: []) }
// A string has its size before it, with a zero at the end.
val text : str ⇒ list⟨part⟩ = fun s { let n = length s + 1u64; W[n] :: S[s] :: B[0u64] :: S[padding n] :: [] }

type received = { object : uint64 ; code : uint64 ; body : str ; input : input }
val receive_message : input → connection → fails⟨task_error⟩ →ꜝ received = fun i c fail {
  let r = read_bytes i c 8u64 fail; let t = r.bytes; let object = get32 t 0u64; let code = get16 t 4u64; let size = get16 t 6u64;
  if size < 8u64 { wrong r.input.out fail } else {
    let r = read_bytes r.input c (size - 8u64) fail; { object = object, code = code, body = r.bytes, input = r.input } } }

// The numbers that we give to the objects. The ones after 12 are for the pictures.
type globals = { compositor : uint64 ; memory : uint64 ; shell : uint64 ; seat : uint64 }
val rec read_globals : ∀o, sized64⟨o⟩ ⇒ input → connection → globals → fails⟨task_error⟩ →ꜝ { input : input ; globals : globals } =
  fun k i c g fail {
    let r = receive_message i c fail;
    case k {
      0u64     → wrong r.input.out fail
      k + 1u64 →
        if r.object =? 3u64 { { input = r.input, globals = g } } else {
          if r.object =? 1u64 && r.code =? 0u64 { wrong r.input.out fail } else {
            let n = get32 r.body 0u64; let size = get32 r.body 4u64; let name = slice r.body 8u64 (if size =? 0u64 { 0u64 } else { size - 1u64 });
            let g : globals =
              if r.object =? 2u64 && r.code =? 0u64 {
                if str_equal name "wl_compositor" { { g with compositor = n } } else { if str_equal name "wl_shm" { { g with memory = n } } else {
                if str_equal name "xdg_wm_base" { { g with shell = n } } else { if str_equal name "wl_seat" { { g with seat = n } } else { g } } } }
              } else { g };
            read_globals k r.input c g fail } } } }

// [next] is the number of the next picture. [width] and [height] are the last size that the server asked, and [x] and [y] the
// place of the mouse.
type wayland_window =
  { link : connection ; next : uint64 ; width : uint64 ; height : uint64 ; place : place }
type wayland_opened = { input : input ; window : wayland_window }

// The name of the socket of the server, if there is one.
val wayland_name : {} ⇒ꜝ option⟨str⟩ = fun _ {
  case variable "WAYLAND_DISPLAY" {
    None    → none
    Some[n] →
      if at n 0u64 =?₈ '/' { some n } else {
        case variable "XDG_RUNTIME_DIR" { None → none | Some[d] → some (concat (d :: "/" :: n :: [])) } } } }

val wayland_open : out → poll ⇒ str ⇒ str ⇒ uint64 ⇒ uint64 ⇒ fails⟨task_error⟩ →ꜝ wayland_opened = fun out p name title w h fail {
  let r : option⟨connection⟩ = catch_io (fun fail { let s = connect_local name fail; some (new_connection p s 1u64 fail) }) (fun e { none });
  case r {
    None    → wrong out fail
    Some[c] →
      let i : input = { out = out, rest = "" };
      let i = send i c (concat (message 1u64 1u64 (W[2u64] :: []) :: message 1u64 0u64 (W[3u64] :: []) :: [])) fail;
      let r = read_globals (sized 1000u64) i c { compositor = 0u64, memory = 0u64, shell = 0u64, seat = 0u64 } fail; let g = r.globals;
      if g.compositor =? 0u64 || g.memory =? 0u64 || g.shell =? 0u64 { wrong r.input.out fail } else {
        let bind = fun n name id { message 2u64 0u64 (W[n] :: text name @ (W[1u64] :: W[id] :: [])) };
        let mouse : list⟨str⟩ = if g.seat =? 0u64 { [] } else {
          bind g.seat "wl_seat" 7u64 :: message 7u64 0u64 (W[8u64] :: []) :: message 7u64 1u64 (W[9u64] :: []) :: [] };
        let surface =
          bind g.compositor "wl_compositor" 4u64 :: bind g.memory "wl_shm" 5u64 :: bind g.shell "xdg_wm_base" 6u64 :: mouse
          @ (message 4u64 0u64 (W[10u64] :: []) :: message 6u64 2u64 (W[11u64] :: W[10u64] :: []) :: message 11u64 1u64 (W[12u64] :: [])
             :: message 12u64 2u64 (text title) :: message 12u64 3u64 (text title) :: message 10u64 6u64 [] :: []);
        let i = send r.input c (concat surface) fail;
        { input = i, window = { link = c, next = 13u64, width = w, height = h, place = { x = 0u64, y = 0u64 } } } } } }

val rec send_with : ∀o, sized64⟨o⟩ ⇒ input → connection → str → str → fails⟨task_error⟩ →ꜝ input = fun k i c s t fail {
  let n = length s; let m = length t; use leq_refl64 n; use leq_refl64 m; let r = c_send_with_file c.socket s t n m {} {};
  if r <ᵢ₆₄ 0i64 {
    if must_wait r { case k { 0u64 → wrong i.out fail | k + 1u64 → send_with k { out = ready i.out c Send fail, rest = i.rest } c s t fail } }
    else { fail { error = error_of r, out = i.out } }
  } else { let d = i64_to_u64 r; if d =? n { i } else { send i c (slice s d (n - d)) fail } } }

// The picture is a file that the server reads. The server says when it does not need it any more.
val wayland_show : input → wayland_window → picture → fails⟨task_error⟩ →ꜝ wayland_opened = fun i x p fail {
  let size = length p.bytes; let pool = x.next; let buffer = pool + 1u64;
  let i = send_with (sized 1000u64) i x.link (message 5u64 0u64 (W[pool] :: W[size] :: [])) p.bytes fail;
  let i = send i x.link (concat (message pool 0u64 (W[buffer] :: W[0u64] :: W[p.width] :: W[p.height] :: W[4u64 * p.width] :: W[1u64] :: [])
    :: message pool 1u64 [] :: message 10u64 1u64 (W[buffer] :: W[0u64] :: W[0u64] :: [])
    :: message 10u64 2u64 (W[0u64] :: W[0u64] :: W[p.width] :: W[p.height] :: []) :: message 10u64 6u64 [] :: [])) fail;
  { input = i, window = { (x : wayland_window) with next = buffer + 1u64 } } }

type wayland_event = { event : event ; input : input ; window : wayland_window }
// The place of the mouse has 8 bits after the point.
val moved : input ⇒ wayland_window ⇒ str ⇒ uint64 ⇒ wayland_event = fun i x t k {
  let p : place = { x = signed 24u64 (get32 t k / 256u64), y = signed 24u64 (get32 t (k + 4u64) / 256u64) };
  let w : wayland_window = { (x : wayland_window) with place = p }; { event = Move[p], input = i, window = w } }
val mouse_event : input ⇒ wayland_window ⇒ uint64 ⇒ str ⇒ wayland_event = fun i x code t {
  if code =? 0u64 { moved i x t 8u64 } else {
  if code =? 2u64 { moved i x t 4u64 } else {
  let b = get32 t 8u64;
  let n = if b =? 272u64 { 1u64 } else { if b =? 273u64 { 3u64 } else { if b =? 274u64 { 2u64 } else { 0u64 } } };
  let m : mouse = { place = x.place, button = n };
  if code =? 3u64 && 0u64 < n {
    let e : event = if get32 t 12u64 =? 1u64 { Press[m] } else { Release[m] }; { event = e, input = i, window = x } } else {
    { event = Other, input = i, window = x } } } } }
// A size of 0 lets us choose.
val asked_size : wayland_window ⇒ str ⇒ wayland_window = fun x t {
  let w = get32 t 0u64; let h = get32 t 4u64;
  if 0u64 < w && 0u64 < h { { (x : wayland_window) with width = w, height = h } } else { x } }

val wayland_next : input → wayland_window → fails⟨task_error⟩ →ꜝ wayland_event = fun i x fail {
  let r = receive_message i x.link fail; let t = r.body; let i = r.input; let o = r.object; let code = r.code;
  let reply = fun i m fail { { event = Other, input = send i x.link m fail, window = x } };
  if o =? 1u64 && code =? 0u64 { wrong i.out fail } else {
  if o =? 6u64 { reply i (message 6u64 3u64 (W[get32 t 0u64] :: [])) fail } else {
  if o =? 8u64 { mouse_event i x code t } else {
  if o =? 9u64 && code =? 3u64 && get32 t 12u64 =? 1u64 { { event = Key[get32 t 8u64 + 8u64], input = i, window = x } } else {
  if o =? 11u64 {
    let i = send i x.link (message 11u64 4u64 (W[get32 t 0u64] :: [])) fail;
    { event = Size[{ width = x.width, height = x.height }], input = i, window = x } } else {
  if o =? 12u64 && code =? 1u64 { { event = Close, input = i, window = x } } else {
  if o =? 12u64 && code =? 0u64 { { event = Other, input = i, window = asked_size x t } } else {
  // the server has finished with this picture
  if 12u64 < o && code =? 0u64 { reply i (message o 0u64 []) fail } else { { event = Other, input = i, window = x } } } } } } } } } }

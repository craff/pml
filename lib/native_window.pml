// A window of Windows or macOS. A thread in C owns it: it writes the events on a socket, 16 bytes for each one.
include lib.bool
include lib.option
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.int32
include lib.array
include lib.string
include lib.error
include lib.file
include lib.socket
include lib.poll
include lib.scheduler
include lib.tasks
include lib.event
include lib.wire
include lib.picture

// A table with one byte for each number.
val number_at : str ⇒ uint64 ⇒ uint64 = fun t n { if n < length t { get8 t n } else { 0u64 } }

// The numbers of the keys for Linux, 8 less than the ones of X11.
#if windows
extern "lib/window_windows.h" type native = "struct pml_window *"
extern "lib/window_windows.h" val c_open_window : ∀s∈str, ∀n w h∈uint64, n ≤ length s ⇒ꜝ native = "pml_window_open(s, n, w, h)"
extern "lib/window_windows.h" val c_window_error : ∀x∈native, {} ⇒ꜝ int32 = "x->error"
extern "lib/window_windows.h" val c_window_socket : ∀x∈native, {} ⇒ꜝ socket = "x->client"
extern "lib/window_windows.h" val c_show : ∀x∈native, ∀s∈str, ∀n w h∈uint64, n ≤ length s ⇒ꜝ int32 = "pml_window_show(x, s, n, w, h)"
// The keys from 0x147 to 0x15d.
val moving_keys : str = "\x66\x67\x68\x00\x69\x00\x6a\x00\x6b\x6c\x6d\x6e\x6f\x00\x00\x00\x00\x00\x00\x00\x7d\x7e\x7f"
val key_of_system : uint64 ⇒ uint64 = fun k {
  if k < 256u64 { k } else { if k =? 284u64 { 96u64 } else { if k =? 285u64 { 97u64 } else { if k =? 309u64 { 98u64 } else {
  if k =? 312u64 { 100u64 } else { if k < 327u64 { 0u64 } else { number_at moving_keys (k - 327u64) } } } } } } }
#elif macos
extern "lib/window_macos.h" type native = "struct pml_window *"
extern "lib/window_macos.h" val c_open_window : ∀s∈str, ∀n w h∈uint64, n ≤ length s ⇒ꜝ native = "pml_window_open(s, n, w, h)"
extern "lib/window_macos.h" val c_window_error : ∀x∈native, {} ⇒ꜝ int32 = "x->error"
extern "lib/window_macos.h" val c_window_socket : ∀x∈native, {} ⇒ꜝ socket = "x->client"
extern "lib/window_macos.h" val c_show : ∀x∈native, ∀s∈str, ∀n w h∈uint64, n ≤ length s ⇒ꜝ int32 = "pml_window_show(x, s, n, w, h)"
val all_keys : str = "\x1e\x1f\x20\x21\x23\x22\x2c\x2d\x2e\x2f\x56\x30\x10\x11\x12\x13\x15\x14\x02\x03\x04\x05\x07\x06\x0d\x0a\x08\x0c\x09\x0b\x1b\x18\x16\x1a\x17\x19\x1c\x26\x24\x28\x25\x27\x2b\x33\x35\x31\x32\x34\x0f\x39\x29\x0e\x00\x01\x7e\x7d\x2a\x3a\x38\x1d\x36\x64\x61\x00\x00\x53\x00\x37\x00\x4e\x00\x45\x00\x00\x00\x62\x60\x00\x4a\x00\x00\x00\x52\x4f\x50\x51\x4b\x4c\x4d\x47\x00\x48\x49\x00\x00\x00\x3f\x40\x41\x3d\x42\x43\x00\x57\x00\x00\x00\x00\x00\x44\x00\x58\x00\x00\x6e\x66\x68\x6f\x3e\x6b\x3c\x6d\x3b\x69\x6a\x6c\x67"
val key_of_system : uint64 ⇒ uint64 = fun k { number_at all_keys k }
#endif

#if windows || macos
type native_window = { link : connection ; native : native }
type native_opened = { input : input ; window : native_window }
val native_open : out → poll ⇒ str ⇒ uint64 ⇒ uint64 ⇒ fails⟨task_error⟩ →ꜝ native_opened = fun out p title w h fail {
  let n = length title; use leq_refl64 n; let x = c_open_window title n w h {}; let e = c_window_error x {};
  if e =?ᵢ₃₂ 0i32 {
    let r : option⟨connection⟩ = catch_io (fun fail { some (new_connection p (c_window_socket x {}) 1u64 fail) }) (fun e { none });
    case r { None → wrong out fail | Some[c] → { input = { out = out, rest = "" }, window = { link = c, native = x } } }
  } else { fail { error = { code = e }, out = out } } }
val native_show : input → native_window → picture → fails⟨task_error⟩ →ꜝ input = fun i x p fail {
  let n = length p.bytes; use leq_refl64 n; let e = c_show x.native p.bytes n p.width p.height {};
  if e =?ᵢ₃₂ 0i32 { i } else { fail { error = { code = e }, out = i.out } } }

type native_event = { event : event ; input : input }
val native_next : input → native_window → fails⟨task_error⟩ →ꜝ native_event = fun i x fail {
  let r = read_bytes i x.link 16u64 fail; let t = r.bytes; let kind = get32 t 0u64; let a = get32 t 4u64; let b = get32 t 8u64;
  let place : place = { x = signed 32u64 a, y = signed 32u64 b }; let m : mouse = { place = place, button = get32 t 12u64 };
  let event : event =
    if kind =? 0u64 { Key[key_of_system a + 8u64] } else { if kind =? 1u64 { Move[place] } else {
    if kind =? 2u64 { Press[m] } else { if kind =? 3u64 { Release[m] } else {
    if kind =? 5u64 { Size[{ width = a, height = b }] } else { if kind =? 6u64 { Close } else { Other } } } } } };
  { event = event, input = r.input } }
#endif

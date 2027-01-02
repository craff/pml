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
include lib.pointer
include lib.unicode

#if windows
extern "lib/window_windows.h" type native = "struct pml_window *"
extern "lib/window_windows.h" val c_open_window : ∀s∈str, ∀n w h∈uint64, n ≤ length s ⇒ꜝ native = "pml_window_open(s, n, w, h)"
extern "lib/window_windows.h" val c_window_error : ∀x∈native, {} ⇒ꜝ int32 = "x->error"
extern "lib/window_windows.h" val c_window_socket : ∀x∈native, {} ⇒ꜝ socket = "x->client"
extern "lib/window_windows.h" val c_show : ∀x∈native, ∀s∈str, ∀n w h∈uint64, n ≤ length s ⇒ꜝ int32 = "pml_window_show(x, s, n, w, h)"
extern "lib/window_windows.h" val c_copy : ∀x∈native, ∀s∈str, ∀n∈uint64, n ≤ length s ⇒ꜝ int32 = "pml_window_copy(x, s, n)"
extern "lib/window_windows.h" val c_point : ∀x∈native, ∀k∈uint64, {} ⇒ꜝ int32 = "pml_window_point(x, k)"
// The number of the window for the card, and its pictures come from it from now on.
extern "lib/window_windows.h" val c_handle : ∀x∈native, {} ⇒ꜝ uint64 = "(uint64_t)(uintptr_t)x->window"
extern "lib/window_windows.h" val c_by_card : ∀x∈native, ∀k∈int32, {} ⇒ꜝ int32 = "x->by_card = k"
extern "lib/window_windows.h" val c_ask : ∀x∈native, {} ⇒ꜝ uint64 = "pml_window_ask(x)"
extern "lib/window_windows.h" val c_take : ∀x∈native, ∀t∈str, ∀n∈uint64, n ≤ length t ⇒ꜝ { t : same_length⟨t⟩ } = "pml_window_take(x, t, n)"
// The special keys of this system.
val special_key : uint64 ⇒ option⟨special⟩ = fun n {
  let f = fun (x:special) { some x };
  if 112u64 ≤ n && n ≤ 135u64 { f Function[n - 111u64] } else { if n =? 8u64 { f Backspace } else {
  if n =? 9u64 { f Tab } else { if n =? 13u64 { f Enter } else { if n =? 27u64 { f Escape } else {
  if n =? 33u64 { f Page_up } else { if n =? 34u64 { f Page_down } else { if n =? 35u64 { f End } else {
  if n =? 36u64 { f Home } else { if n =? 37u64 { f Left } else { if n =? 38u64 { f Up } else { if n =? 39u64 { f Right } else {
  if n =? 40u64 { f Down } else { if n =? 45u64 { f Insert } else { if n =? 46u64 { f Delete } else {
  none } } } } } } } } } } } } } } } }
#elif macos
extern "lib/window_macos.h" type native = "struct pml_window *"
extern "lib/window_macos.h" val c_open_window : ∀s∈str, ∀n w h∈uint64, n ≤ length s ⇒ꜝ native = "pml_window_open(s, n, w, h)"
extern "lib/window_macos.h" val c_window_error : ∀x∈native, {} ⇒ꜝ int32 = "x->error"
extern "lib/window_macos.h" val c_window_socket : ∀x∈native, {} ⇒ꜝ socket = "x->client"
extern "lib/window_macos.h" val c_show : ∀x∈native, ∀s∈str, ∀n w h∈uint64, n ≤ length s ⇒ꜝ int32 = "pml_window_show(x, s, n, w, h)"
extern "lib/window_macos.h" val c_copy : ∀x∈native, ∀s∈str, ∀n∈uint64, n ≤ length s ⇒ꜝ int32 = "pml_window_copy(x, s, n)"
extern "lib/window_macos.h" val c_point : ∀x∈native, ∀k∈uint64, {} ⇒ꜝ int32 = "pml_window_point(x, k)"
extern "lib/window_macos.h" val c_ask : ∀x∈native, {} ⇒ꜝ uint64 = "pml_window_ask(x)"
extern "lib/window_macos.h" val c_take : ∀x∈native, ∀t∈str, ∀n∈uint64, n ≤ length t ⇒ꜝ { t : same_length⟨t⟩ } = "pml_window_take(x, t, n)"
// The special keys of this system.
val special_key : uint64 ⇒ option⟨special⟩ = fun n {
  let f = fun (x:special) { some x };
  if n =? 51u64 { f Backspace } else { if n =? 48u64 { f Tab } else { if n =? 36u64 { f Enter } else {
  if n =? 76u64 { f Enter } else { if n =? 53u64 { f Escape } else { if n =? 116u64 { f Page_up } else {
  if n =? 121u64 { f Page_down } else { if n =? 119u64 { f End } else { if n =? 115u64 { f Home } else {
  if n =? 123u64 { f Left } else { if n =? 126u64 { f Up } else { if n =? 124u64 { f Right } else {
  if n =? 125u64 { f Down } else { if n =? 114u64 { f Insert } else { if n =? 117u64 { f Delete } else {
  if n =? 122u64 { f Function[1u64] } else { if n =? 120u64 { f Function[2u64] } else {
  if n =? 99u64 { f Function[3u64] } else { if n =? 118u64 { f Function[4u64] } else { if n =? 96u64 { f Function[5u64] } else {
  if n =? 97u64 { f Function[6u64] } else { if n =? 98u64 { f Function[7u64] } else { if n =? 100u64 { f Function[8u64] } else {
  if n =? 101u64 { f Function[9u64] } else { if n =? 109u64 { f Function[10u64] } else {
  if n =? 103u64 { f Function[11u64] } else { if n =? 111u64 { f Function[12u64] } else {
  none } } } } } } } } } } } } } } } } } } } } } } } } } } } }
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

// Another program may use the clipboard at this time: then nothing is copied.
val native_copy : native_window → str →ꜝ {} = fun x s { let n = length s; use leq_refl64 n; let _ = c_copy x.native s n {}; {} }
val native_point : native_window → pointer →ꜝ {} = fun x k { let _ = c_point x.native (pointer_number k) {}; {} }
val native_ask : native_window →ꜝ event = fun x {
  let n = c_ask x.native {};
  if n =? 0u64 { Other } else { let t = array_make 0u64 (n - 1u64) 0u8; let m = length t; use leq_refl64 m; if m =? n { let r = c_take x.native t m {}; Paste[r.t] } else { Other } } }

val held_key : sort_of_key ⇒ uint64 ⇒ event = fun k c {
  let bit = fun b { u64_shr c b % 2u64 =? 1u64 }; Key[{ key = k, shift = bit 0u64, command = bit 1u64, alt = bit 2u64 }] }
val letter_typed : uint64 ⇒ uint64 ⇒ event = fun a c { if a < 32u64 || a =? 127u64 || u64_shr c 1u64 % 2u64 =? 1u64 { Other } else { held_key Letter[a] c } }
// On Windows, the letter comes later, except for a shortcut. On macOS, the codes from 63232 are for the special keys.
#if windows
val later_letter : uint64 ⇒ uint64 ⇒ event = fun b c { Other }
#else
val later_letter : uint64 ⇒ uint64 ⇒ event = fun b c { if 63232u64 ≤ b && b < 63744u64 { Other } else { letter_typed b c } }
#endif
val key_down : uint64 ⇒ uint64 ⇒ uint64 ⇒ event = fun a b c {
  case special_key a {
    Some[k] → held_key Special[k] c
    None    → if u64_shr c 1u64 % 2u64 =? 1u64 { if b < 32u64 { Other } else { held_key Letter[small b] c } } else { later_letter b c } } }

type native_event = { event : event ; input : input }
val native_next : input → native_window → fails⟨task_error⟩ →ꜝ native_event = fun i x fail {
  let r = read_bytes i x.link 16u64 fail; let t = r.bytes; let kind = get32 t 0u64; let a = get32 t 4u64; let b = get32 t 8u64;
  let place : place = { x = signed 32u64 a, y = signed 32u64 b }; let m : mouse = { place = place, button = get32 t 12u64 }; let c = get32 t 12u64;
  let event : event =
    if kind =? 0u64 { key_down a b c } else { if kind =? 7u64 { letter_typed a c } else { if kind =? 1u64 { Move[place] } else {
    if kind =? 2u64 { Press[m] } else { if kind =? 3u64 { Release[m] } else {
    if kind =? 5u64 { Size[{ width = a, height = b }] } else { if kind =? 6u64 { Close } else { if kind =? 4u64 { Draw } else { Other } } } } } } } };
  { event = event, input = r.input } }
#endif

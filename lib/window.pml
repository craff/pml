// A window, with the same functions for all the systems.
include lib.bool
include lib.option
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.uint64_rec
include lib.uint8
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
include lib.card
include lib.pointer
include lib.x11
include lib.wayland
include lib.native_window

#if windows || macos
type window = native_window
type opened = { input : input ; window : window }
type next = { event : event ; input : input ; window : window }

// The size is a wish: the first event gives the real one.
val open_window : out → poll ⇒ str ⇒ uint64 ⇒ uint64 ⇒ fails⟨task_error⟩ →ꜝ opened = fun out p title w h fail {
  let r = native_open out p title w h fail; { input = r.input, window = r.window } }
val show_picture : input → window → picture → fails⟨task_error⟩ →ꜝ opened = fun i x p fail { { input = native_show i x p fail, window = x } }
val next_event : input → window → fails⟨task_error⟩ →ꜝ next = fun i x fail {
  let r = native_next i x fail; { event = r.event, input = r.input, window = x } }
val show_pointer : input → window → pointer → fails⟨task_error⟩ →ꜝ opened = fun i x k fail { native_point x k; { input = i, window = x } }
// Put a text in the clipboard, or ask the one that is there: it comes now or later, in an event [Paste].
val copy_text : input → window → str → fails⟨task_error⟩ →ꜝ opened = fun i x s fail { native_copy x s; { input = i, window = x } }
val ask_text : input → window → fails⟨task_error⟩ →ꜝ next = fun i x fail { { event = native_ask x, input = i, window = x } }
val link_of : window ⇒ connection = fun x { x.link }
// Can the card draw in the window? Then it always does.
#if windows
val give_to_card : card ⇒ window ⇒ꜝ bool = fun c x {
  let _ = c_by_card x.native 1i32 {}; if use_window c (c_handle x.native {}) 0u64 { true } else { let _ = c_by_card x.native 0i32 {}; false } }
#else
val give_to_card : card ⇒ window ⇒ꜝ bool = fun c x { false }
#endif
#if windows
val system_of : window ⇒ str = fun _ { "Windows" }
#else
val system_of : window ⇒ str = fun _ { "macOS" }
#endif
#else
type window = [ X11 of x11_window ; Wayland of wayland_window ]
type opened = { input : input ; window : window }
type next = { event : event ; input : input ; window : window }

// The display is ":0" or ":0.0"; only its number is used.
val display : {} ⇒ꜝ str = fun _ {
  case variable "DISPLAY" { None → "0" | Some[s] → let n = length s;
    if n < 2u64 { "0" } else { if at s (n - 2u64) =?₈ '.' { slice s 1u64 (n - 3u64) } else { slice s 1u64 (n - 1u64) } } } }

// The size is a wish: the first event gives the real one. Wayland is used when there is a server for it.
val open_window : out → poll ⇒ str ⇒ uint64 ⇒ uint64 ⇒ fails⟨task_error⟩ →ꜝ opened = fun out p title w h fail {
  case wayland_name {} {
    Some[n] → let r = wayland_open out p n title w h fail; { input = r.input, window = Wayland[r.window] }
    None    → let r = x11_open out p (display {}) title w h fail; { input = r.input, window = X11[r.window] } } }
val show_picture : input → window → picture → fails⟨task_error⟩ →ꜝ opened = fun i x p fail {
  case x {
    X11[x]     → { input = x11_show i x p fail, window = X11[x] }
    Wayland[x] → let r = wayland_show i x p fail; { input = r.input, window = Wayland[r.window] } } }
val next_event : input → window → fails⟨task_error⟩ →ꜝ next = fun i x fail {
  case x {
    X11[x]     → let r = x11_next i x fail; { event = r.event, input = r.input, window = X11[r.window] }
    Wayland[x] → let r = wayland_next i x fail; { event = r.event, input = r.input, window = Wayland[r.window] } } }
val show_pointer : input → window → pointer → fails⟨task_error⟩ →ꜝ opened = fun i x k fail {
  case x {
    X11[x]     → let r = x11_point i x k fail; { input = r.input, window = X11[r.window] }
    Wayland[x] → let r = wayland_point i x k fail; { input = r.input, window = Wayland[r.window] } } }
val copy_text : input → window → str → fails⟨task_error⟩ →ꜝ opened = fun i x s fail {
  case x {
    X11[x]     → let r = x11_copy i x s fail; { input = r.input, window = X11[r.window] }
    Wayland[x] → let r = wayland_copy i x s fail; { input = r.input, window = Wayland[r.window] } } }
val ask_text : input → window → fails⟨task_error⟩ →ꜝ next = fun i x fail {
  case x {
    X11[x]     → { event = Other, input = x11_ask i x fail, window = X11[x] }
    Wayland[x] → let r = wayland_ask i x fail; { event = r.event, input = r.input, window = Wayland[r.window] } } }
val link_of : window ⇒ connection = fun x { case x { X11[x] → x.link | Wayland[x] → x.link } }
val give_to_card : card ⇒ window ⇒ꜝ bool = fun c x { case x { X11[x] → use_window c x.id x.visual | Wayland[_] → false } }
val system_of : window ⇒ str = fun x { case x { X11[_] → "X11" | Wayland[_] → "Wayland" } }
#endif
// Wait for the next event, but not after the time [until].
val wait_event : input → window → uint64 → fails⟨task_error⟩ →ꜝ heard = fun i x until fail {
  wait_bytes (sized 18446744073709551615u64) i (link_of x) until fail }

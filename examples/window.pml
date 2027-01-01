// A window with a triangle. It is drawn again for each new size, and the escape key or the button of the window closes it.
include lib.bool
include lib.option
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.uint8
include lib.float32
include lib.string
include lib.string_print
include lib.chars
include lib.error
include lib.file
include lib.environment
include lib.poll
include lib.scheduler
include lib.tasks
include lib.shader
include lib.picture
include lib.x11
include examples.shaders

val rec events : ∀o, sized64⟨o⟩ ⇒ input → window → uint64 → uint64 → fails⟨task_error⟩ →ꜝ out = fun k i x w h fail {
  let r = next_event i x fail; let i = r.input;
  case k {
    0u64     → i.out
    k + 1u64 →
      case r.event {
        Close   → i.out
        Key[n]  → if n =? 9u64 { i.out } else { events k i x w h fail }
        Click[_] → events k i x w h fail
        Draw    → let i = show_picture i x (draw triangle {} w h) fail; events k i x w h fail
        Size[s] → if s.width =? w && s.height =? h { events k i x w h fail } else {
                    let i = show_picture i x (draw triangle {} s.width s.height) fail; events k i x s.width s.height fail }
        Other   → events k i x w h fail } } }

// The display is ":0" or ":0.0"; only its number is used.
val display : {} ⇒ꜝ str = fun _ {
  case variable "DISPLAY" { None → "0" | Some[s] → let n = length s;
    if n < 2u64 { "0" } else { if at s (n - 2u64) =?₈ '.' { slice s 1u64 (n - 3u64) } else { slice s 1u64 (n - 1u64) } } } }

val main : {} =
  try fail {
    let p = new_poll fail;
    run p 4095u64 (fun out {
      let out = attempt out (fun out fail {
        let o = open_window out p (display {}) "PML" 640u64 480u64 fail;
        events (sized 18446744073709551615u64) o.input o.window 640u64 480u64 fail }) (fun e { print_str (error_name e.error); print "\n"; e.out });
      finish out }) fail;
    close_poll p }
  with e { print_str (error_name e); print "\n" }

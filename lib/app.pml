// A program with a window: a document, what it shows, and what each message does to it.
include lib.bool
include lib.option
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.string
include lib.error
include lib.file
include lib.poll
include lib.scheduler
include lib.tasks
include lib.wire
include lib.shader
include lib.picture
include lib.scene
include lib.window

type app⟨d,m⟩ = { start : d ; view : d ⇒ scene⟨m⟩ ; step : m ⇒ d ⇒ d }

val rec events : ∀d m, ∀o, sized64⟨o⟩ ⇒ app⟨d,m⟩ ⇒ d → input → window → uint64 → uint64 → fails⟨task_error⟩ →ꜝ out = fun k a d i x w h fail {
  let r = next_event i x fail; let i = r.input; let x = r.window;
  case k {
    0u64     → i.out
    k + 1u64 →
      case r.event {
        Close    → i.out
        Draw     → let r = show_picture i x (draw_scene black (a.view d) w h) fail; events k a d r.input r.window w h fail
        Size[s]  → let w = s.width; let h = s.height;
                   let r = show_picture i x (draw_scene black (a.view d) w h) fail; events k a d r.input r.window w h fail
        Press[p] →
          case click_scene (a.view d) w h p.place.x p.place.y {
            None    → events k a d i x w h fail
            Some[m] → let d = a.step m d; let r = show_picture i x (draw_scene black (a.view d) w h) fail; events k a d r.input r.window w h fail }
        Key[_]   → events k a d i x w h fail
        Move[_]  → events k a d i x w h fail
        Release[_] → events k a d i x w h fail
        Other    → events k a d i x w h fail } } }

// Until the window is closed.
val run_app : ∀d m, app⟨d,m⟩ ⇒ str ⇒ uint64 ⇒ uint64 ⇒ fails⟨io_error⟩ →ꜝ {} = fun a title w h fail {
  let p = new_poll fail;
  run p 4095u64 (fun out {
    let out = attempt out (fun out fail {
      let r = open_window out p title w h fail; events (sized 18446744073709551615u64) a a.start r.input r.window w h fail }) (fun e { fail e.error });
    finish out }) fail;
  close_poll p }

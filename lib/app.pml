// A program with a window: a document, what it shows, and what each message does to it.
include lib.bool
include lib.option
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.float32
include lib.string
include lib.error
include lib.file
include lib.poll
include lib.scheduler
include lib.tasks
include lib.event
include lib.wire
include lib.picture
include lib.drawing
include lib.card
include lib.window
include lib.control
include lib.theme

// [s] is what the objects of the window remember. The view is computed from the document only. The program ends when the document is
// [finished], or when the window is closed.
type app⟨d,m⟩ = ∃s:ο, { start : d ; view : d ⇒ control⟨s,m⟩ ; step : m ⇒ d ⇒ d ; finished : d ⇒ bool }

// [late] says if the window does not show the last document.
type shown⟨d,s⟩ = { document : d ; state : s ; width : uint64 ; height : uint64 ; late : bool }
val whole : uint64 ⇒ uint64 ⇒ box = fun w h { { left = 0u64, top = 0u64, width = w, height = h } }
val drawings : ∀s m, theme ⇒ control⟨s,m⟩ ⇒ s ⇒ uint64 ⇒ uint64 ⇒ list⟨drawing⟩ = fun t c s w h {
  let b = whole w h; let back : plate = { box = b, high = t.back, low = t.back, border = t.back, round = 0f32 };
  drawn b Plate[back] :: c.draw t b b s }
val resized : ∀d s, shown⟨d,s⟩ ⇒ uint64 ⇒ uint64 ⇒ bool ⇒ shown⟨d,s⟩ = fun x w h late {
  { document = x.document, state = x.state, width = w, height = h, late = late } }
val some_message : ∀m, list⟨m⟩ ⇒ bool = fun l { case l { [] → false | _ :: _ → true } }
val react_to : ∀d s m, theme ⇒ (d ⇒ control⟨s,m⟩) ⇒ (m ⇒ d ⇒ d) ⇒ event ⇒ shown⟨d,s⟩ ⇒ shown⟨d,s⟩ = fun t view step e x {
  let act = fun _ {
    let r = (view x.document).react t (whole x.width x.height) e x.state;
    let changed = r.changed || some_message r.messages;
    { document = fold_left (fun d m { step m d }) x.document r.messages, state = r.state, width = x.width, height = x.height, late = x.late || changed } };
  case e {
    Size[s] → resized x s.width s.height true
    Draw    → resized x x.width x.height true
    Key[_] → act {} | Move[_] → act {} | Press[_] → act {} | Release[_] → act {} | Close → x | Other → x } }

val is_close : event ⇒ bool = fun e {
  case e { Close → true | Size[_] → false | Draw → false | Key[_] → false | Move[_] → false | Press[_] → false | Release[_] → false | Other → false } }
val rec events : ∀d s m, ∀o, sized64⟨o⟩ ⇒ card ⇒ theme ⇒ (d ⇒ control⟨s,m⟩) ⇒ (m ⇒ d ⇒ d) ⇒ (d ⇒ bool) ⇒ input → window → shown⟨d,s⟩ → fails⟨task_error⟩ →ꜝ out =
  fun k c t view step finished i w x fail {
    case k {
      0u64     → i.out
      k + 1u64 →
        // the other events that are there come before the next picture
        if finished x.document { i.out } else { if x.late && length i.rest =? 0u64 {
          let l = all_on c (drawings t (view x.document) x.state x.width x.height);
          let r = show_picture i w (draw_all l x.width x.height) fail;
          events k c t view step finished r.input r.window (resized x x.width x.height false) fail
        } else {
          let r = next_event i w fail;
          if is_close r.event { r.input.out }
          else { events k c t view step finished r.input r.window (react_to t view step r.event x) fail } } } } }

// Until the window is closed.
val run_app : ∀d m, app⟨d,m⟩ ⇒ str ⇒ uint64 ⇒ uint64 ⇒ fails⟨io_error⟩ →ꜝ {} = fun a title w h fail {
  let p = new_poll fail; let t = light 15f32; let c = open_card {};
  run p 4095u64 (fun out {
    let out = attempt out (fun out fail {
      let r = open_window out p title w h fail;
      events (sized 18446744073709551615u64) c t a.view a.step a.finished r.input r.window
        { document = a.start, state = (a.view a.start).start, width = w, height = h, late = false } fail }) (fun e { fail e.error });
    finish out }) fail;
  close_poll p }

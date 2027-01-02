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
include lib.chars
include lib.error
include lib.file
include lib.environment
include lib.poll
include lib.scheduler
include lib.tasks
include lib.event
include lib.unicode
include lib.wire
include lib.picture
include lib.pointer
include lib.drawing
include lib.repaint
include lib.png
include lib.card
include lib.window
include lib.time
include lib.control
include lib.theme

// While [running], the document receives [tick] about 60 times each second, with the number of milliseconds since the last time, at most 100.
type clock⟨d,m⟩ = { running : d ⇒ bool ; tick : uint64 ⇒ list⟨m⟩ }
val no_clock : ∀d m, clock⟨d,m⟩ = { running = fun _ { false }, tick = fun _ { [] } }
// What the program does outside of the window, for example writing a file. When the document is [wanted], [perform] does it once after an event,
// and gives the messages that say what happened. So [step] has no effect, and the proofs are about all that the document becomes.
type effects⟨d,m⟩ = { wanted : d ⇒ bool ; perform : d ⇒ꜝ list⟨m⟩ }
val no_effects : ∀d m, effects⟨d,m⟩ = { wanted = fun _ { false }, perform = fun _ { [] } }
// The program ends when the document is [finished]. When the user closes the window, [asked] gives messages, for example to ask a question if the
// document is not saved: the program only ends at once if there are none.
type ending⟨d,m⟩ = { finished : d ⇒ bool ; asked : d ⇒ list⟨m⟩ }
val when_closed : ∀d m, ending⟨d,m⟩ = { finished = fun _ { false }, asked = fun _ { [] } }
// The drawings [m] are over the ones of [l].
val drawn_over : list⟨drawing⟩ ⇒ list⟨drawing⟩ ⇒ list⟨drawing⟩ = fun l m { l @ m }
// [s] is what the objects of the window remember. The view is computed from the document only.
type app⟨d,m⟩ = ∃s:ο, { start : d ; view : d ⇒ control⟨s,m⟩ ; step : m ⇒ d ⇒ d ; ending : ending⟨d,m⟩ ; clock : clock⟨d,m⟩
                 ; effects : effects⟨d,m⟩ }

// [late] says if the window does not show the last document.
type shown⟨d,s⟩ = { document : d ; state : s ; width : uint64 ; height : uint64 ; late : bool ; date : uint64 }
val drawings : ∀s m, theme ⇒ control⟨s,m⟩ ⇒ s ⇒ uint64 ⇒ uint64 ⇒ list⟨drawing⟩ = fun t c s w h {
  let b = whole w h; let back : plate = { box = b, high = t.back, low = t.back, border = t.back, round = 0f32 };
  drawn b Plate[back] :: c.draw t b b s }
val resized : ∀d s, shown⟨d,s⟩ ⇒ uint64 ⇒ uint64 ⇒ bool ⇒ shown⟨d,s⟩ = fun x w h late {
  { document = x.document, state = x.state, width = w, height = h, late = late, date = x.date } }
val some_message : ∀m, list⟨m⟩ ⇒ bool = fun l { case l { [] → false | _ :: _ → true } }
val react_to : ∀d s m, theme ⇒ (d ⇒ control⟨s,m⟩) ⇒ (m ⇒ d ⇒ d) ⇒ event ⇒ shown⟨d,s⟩ ⇒ shown⟨d,s⟩ = fun t view step e x {
  let act = fun _ {
    let r = (view x.document).react t (whole x.width x.height) e x.state;
    let changed = r.changed || some_message r.messages;
    { document = fold_left (fun d m { step m d }) x.document r.messages, state = r.state, width = x.width, height = x.height, late = x.late || changed, date = x.date } };
  case e {
    Size[s] → resized x s.width s.height true
    Draw    → resized x x.width x.height true
    Key[_] → act {} | Move[_] → act {} | Press[_] → act {} | Release[_] → act {} | Close → x | Paste[_] → act {} | Other → x } }

// The document after these messages.
val told : ∀d s m, (m ⇒ d ⇒ d) ⇒ list⟨m⟩ ⇒ shown⟨d,s⟩ ⇒ shown⟨d,s⟩ = fun step l x {
  { document = fold_left (fun d m { step m d }) x.document l, state = x.state, width = x.width, height = x.height, late = true, date = x.date } }
val after_effects : ∀d s m, effects⟨d,m⟩ ⇒ (m ⇒ d ⇒ d) ⇒ shown⟨d,s⟩ ⇒ꜝ shown⟨d,s⟩ = fun e step x {
  if e.wanted x.document {
    let l = e.perform x.document; told step l x
  } else { x } }

// The shortcuts of the clipboard and Tab, before the objects of the window. Without a text that is selected, or that is being written, the keys are for them.
type shortcut = [ Copy ; Cut ; Ask ; Next of bool ; No_shortcut ]
val shortcut_of : event ⇒ shortcut = fun e {
  case e {
    Key[k] →
      case k.key {
        Letter[c]  → let c = small c; if not k.command { No_shortcut } else { if c =? 99u64 { Copy } else { if c =? 120u64 { Cut } else { if c =? 118u64 { Ask } else { No_shortcut } } } }
        Special[s] → case s { Tab → if k.command || k.alt { No_shortcut } else { Next[k.shift] } | _ → No_shortcut } }
    _ → No_shortcut } }
// The keys are for the next text, and for the first one after the last one. Nothing changes if there is none.
val next_text : ∀s, writes⟨s⟩ ⇒ bool ⇒ s ⇒ s = fun w back x {
  let r = w.focus back false x; if r.leaves || not r.seen { let q = w.focus back true r.state; q.state } else { r.state } }
val is_close : event ⇒ bool = fun e {
  case e { Close → true | Size[_] → false | Draw → false | Key[_] → false | Move[_] → false | Press[_] → false | Release[_] → false | Paste[_] → false | Other → false } }
// What a shortcut does, and the event that is left for the objects: after a cut, an empty text replaces the one that is selected.
type heard_event⟨d,s⟩ = { event : event ; input : input ; window : window ; shown : shown⟨d,s⟩ }
val use_shortcut : ∀d s m, input → window → control⟨s,m⟩ → event → shown⟨d,s⟩ → fails⟨task_error⟩ →ꜝ heard_event⟨d,s⟩ = fun i w c e x fail {
  let same = fun _ { { event = e, input = i, window = w, shown = x } };
  let copied = fun f fail { let s = c.writes.selection x.state; if length s =? 0u64 { same {} } else { let r = copy_text i w s fail; { event = f, input = r.input, window = r.window, shown = x } } };
  case shortcut_of e {
    Copy        → copied Other fail
    Cut         → copied Paste[""] fail
    Ask         → let r = ask_text i w fail; { event = r.event, input = r.input, window = r.window, shown = x }
    Next[back]  →
      let s = next_text c.writes back x.state;
      { event = Other, input = i, window = w, shown = { document = x.document, state = s, width = x.width, height = x.height, late = true, date = x.date } }
    No_shortcut → same {} } }

//// The form of the mouse ///////////////////////////////////////////////////

// [zones] are the drawings that give it, the last one first. It does not change while a button is [held]. [shown] is the one that the window has.
type hover = { zones : list⟨drawing⟩ ; place : place ; held : bool ; shown : option⟨pointer⟩ }
val no_hover : hover = { zones = [], place = { x = 0u64, y = 0u64 }, held = false, shown = None }
val zones_of : list⟨drawing⟩ ⇒ list⟨drawing⟩ = fun l {
  fold_left (fun m d { case d.form { Pointer[_] → d :: m | Plate[_] → m | Text[_] → m | Picture[_] → m | Scene[_] → m | Hole[_] → m } }) [] l }
val rec pointer_at : list⟨drawing⟩ ⇒ place ⇒ pointer = fun l p {
  case l { [] → Arrow | d :: l →
    case d.form { Pointer[k] → if is_in d.clip p { k } else { pointer_at l p } | Plate[_] → pointer_at l p | Text[_] → pointer_at l p
                  Picture[_] → pointer_at l p | Scene[_] → pointer_at l p | Hole[_] → pointer_at l p } } }
val hover_after : event ⇒ hover ⇒ hover = fun e h {
  let at = fun p held { { zones = h.zones, place = p, held = held, shown = h.shown } };
  case e {
    Move[p] → at p h.held | Press[m] → at m.place (h.held || m.button ≤ 3u64) | Release[m] → at m.place false
    Key[_] → h | Draw → h | Size[_] → h | Close → h | Paste[_] → h | Other → h } }
val same_pointer : option⟨pointer⟩ ⇒ pointer ⇒ bool = fun o k { case o { None → false | Some[q] → pointer_number q =? pointer_number k } }
type hovered = { input : input ; window : window ; hover : hover }
val update_pointer : input → window → hover → fails⟨task_error⟩ →ꜝ hovered = fun i w h fail {
  let k = pointer_at h.zones h.place;
  if h.held || same_pointer h.shown k { { input = i, window = w, hover = h } } else {
    let r = show_pointer i w k fail; { input = r.input, window = r.window, hover = { zones = h.zones, place = h.place, held = h.held, shown = Some[k] } } } }

//// What draws, and how fast ////////////////////////////////////////////////

// The key F12 shows it in the window, and hides it. [text] says what the window and the card are, and it is "" before the first time. [count] pictures
// were drawn since the time [since], [rate] in the second before, and the last one took [took] milliseconds. [notice] is a message of the last key F9.
type watch = { shown : bool ; text : str ; since : uint64 ; count : uint64 ; rate : uint64 ; took : uint64 ; notice : str }
val is_function_key : uint64 ⇒ event ⇒ bool = fun n e {
  case e { Key[k] → case k.key { Special[s] → case s { Function[i] → i =? n | _ → false } | Letter[_] → false } | _ → false } }
val card_text : card ⇒ window ⇒ꜝ str = fun c w {
  let s = card_name c; if length s =? 0u64 { let why = card_message c; concat (system_of w :: ", no card (" :: why :: ")" :: []) } else { concat (system_of w :: ", " :: s :: []) } }
val switch_watch : card ⇒ window ⇒ watch ⇒ꜝ watch = fun c w x {
  { shown = not x.shown, text = if x.shown { x.text } else { card_text c w }, since = now {}, count = 0u64, rate = 0u64, took = 0u64, notice = "" } }
// A picture was drawn from the time [start] to [time].
val after_picture : uint64 ⇒ uint64 ⇒ watch ⇒ watch = fun start time x {
  let n = x.count + 1u64; let past = time - x.since; let took = time - start;
  if past < 1000u64 { { shown = x.shown, text = x.text, since = x.since, count = n, rate = x.rate, took = took, notice = x.notice } }
  else { { shown = x.shown, text = x.text, since = time, count = 0u64, rate = if 0u64 < past { n * 1000u64 / past } else { 0u64 }, took = took, notice = x.notice } } }
val draw_line_of_text : theme ⇒ uint64 ⇒ uint64 ⇒ str ⇒ list⟨drawing⟩ = fun t top w s {
  let b : box = { left = 0u64, top = top, width = smallest w (text_width t.face s + 12u64), height = t.face.line + 8u64 };
  drawn b Plate[{ box = b, high = t.ink, low = t.ink, border = t.ink, round = 0f32 }] :: text_in t b b 6u64 s t.paper :: [] }
val draw_watch : theme ⇒ uint64 ⇒ watch ⇒ list⟨drawing⟩ = fun t w x {
  let l : list⟨drawing⟩ = if length x.notice =? 0u64 { [] } else { draw_line_of_text t (t.face.line + 8u64) w x.notice };
  if x.shown { drawn_over (draw_line_of_text t 0u64 w (concat (x.text :: ", " :: decimal x.rate :: " pictures per second, the last one in " :: decimal x.took :: " ms" :: []))) l } else { l } }
val with_notice : str ⇒ watch ⇒ watch = fun s x {
  { shown = x.shown, text = x.text, since = x.since, count = x.count, rate = x.rate, took = x.took, notice = s } }

val forget_notice : event ⇒ watch ⇒ watch = fun e x { case e { Key[_] → with_notice "" x | Press[_] → with_notice "" x | _ → x } }

//// Saving the picture //////////////////////////////////////////////////////

// The key F9 writes the first scene of the window in a file, or the whole window if it has none.
val rec first_scene : box ⇒ list⟨drawing⟩ ⇒ box = fun all l {
  case l { [] → all | d :: l → if not_scene d { first_scene all l } else { let b = common all (drawing_box d); if is_empty_box b { first_scene all l } else { b } } } }
// A file that does not exist yet.
val rec new_name : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ꜝ str = fun k n {
  let name = concat ("picture-" :: decimal n :: ".png" :: []);
  case k { 0u64 → name | k + 1u64 →
    let there : bool = delim { catch_io (fun fail { let f = open_read name fail; close_file f; true }) (fun e { false }) }; if there { new_name k (n + 1u64) } else { name } } }
val save_picture : card ⇒ list⟨drawing⟩ ⇒ uint64 ⇒ uint64 ⇒ꜝ str = fun c l w h {
  let p = paint_part (all_on c l) (first_scene (whole w h) l); let name = new_name (sized 100000u64) 1u64;
  let error : option⟨io_error⟩ = delim { catch_io (fun fail { write_file name (png p) fail; none }) (fun e { some e }) };
  case error { None → concat ("the picture is in " :: name :: []) | Some[e] → concat ("the picture cannot be written: " :: error_name e :: []) } }

//// The loop ////////////////////////////////////////////////////////////////

val if_closed : ∀d m, event ⇒ (d ⇒ list⟨m⟩) ⇒ d ⇒ list⟨m⟩ = fun e f d { if is_close e { f d } else { [] } }
// The card draws in the window if [by_card], and [sides] is what it has. Otherwise each picture is sent to the window.
type screen = { by_card : bool ; sides : sides }
type shown_on = { input : input ; window : window ; screen : screen }
val show_on : card → input → window → screen → list⟨drawing⟩ → uint64 → uint64 → fails⟨task_error⟩ →ꜝ shown_on = fun c i x s l w h fail {
  if s.by_card { { input = i, window = x, screen = { by_card = true, sides = show_drawings c s.sides l w h } } } else {
    let r = show_picture i x (draw_all (all_on c l) w h) fail; { input = r.input, window = r.window, screen = s } } }
val rec events : ∀d s m, ∀o, sized64⟨o⟩ ⇒ card ⇒ theme ⇒ (d ⇒ control⟨s,m⟩) ⇒ (m ⇒ d ⇒ d) ⇒ ending⟨d,m⟩ ⇒ clock⟨d,m⟩ ⇒ effects⟨d,m⟩ ⇒ watch ⇒ screen ⇒ hover ⇒ input → window → shown⟨d,s⟩ → fails⟨task_error⟩ →ꜝ out =
  fun k c t view step ending clock effects watch screen hover i w x fail {
    case k {
      0u64     → i.out
      k + 1u64 →
        // the other events that are there come before the next picture
        if ending.finished x.document { i.out } else { if x.late && length i.rest =? 0u64 {
          let start = if watch.shown { now {} } else { 0u64 };
          let l = drawn_over (drawings t (view x.document) x.state x.width x.height) (draw_watch t x.width watch);
          let r = show_on c i w screen l x.width x.height fail;
          let watch = if watch.shown { after_picture start (now {}) watch } else { watch };
          events k c t view step ending clock effects watch r.screen { zones = zones_of l, place = hover.place, held = hover.held, shown = hover.shown } r.input r.window (resized x x.width x.height false) fail
        } else {
          let r = update_pointer i w hover fail; let i = r.input; let w = r.window; let hover = r.hover;
          let running = clock.running x.document; let time = now {};
          let h = if running { wait_event i w (x.date + 16u64) fail } else { { input = i, late = false } };
          if h.late {
            let time = now {}; let past = smallest 100u64 (time - x.date);
            let document = fold_left (fun d m { step m d }) x.document (clock.tick past);
            events k c t view step ending clock effects watch screen hover h.input w
              { document = document, state = x.state, width = x.width, height = x.height, late = true, date = time } fail
          } else {
            let r = next_event h.input w fail; let hover = hover_after r.event hover;
            let x = resized x x.width x.height (x.late || 0u64 < length watch.notice); let watch = forget_notice r.event watch;
            if is_function_key 9u64 r.event {
              let said = save_picture c (drawings t (view x.document) x.state x.width x.height) x.width x.height;
              events k c t view step ending clock effects (with_notice said watch) screen hover r.input r.window (resized x x.width x.height true) fail } else {
            if is_function_key 12u64 r.event {
              events k c t view step ending clock effects (switch_watch c r.window watch) screen hover r.input r.window (resized x x.width x.height true) fail } else {
            let asked = if_closed r.event ending.asked x.document;
            if is_close r.event && not (some_message asked) { r.input.out }
            else {
              let heard = use_shortcut r.input r.window (view x.document) r.event x fail;
              let y = if some_message asked { told step asked x } else { react_to t view step heard.event heard.shown }; let y = after_effects effects step y;
              // the clock starts when the document begins to run
              let y = if running { y } else { { document = y.document, state = y.state, width = y.width, height = y.height, late = y.late, date = time } };
              events k c t view step ending clock effects watch screen hover heard.input heard.window y fail } } } } } } } }

// Until the window is closed.
val run_app : ∀d m, app⟨d,m⟩ ⇒ str ⇒ uint64 ⇒ uint64 ⇒ fails⟨io_error⟩ →ꜝ {} = fun a title w h fail {
  let p = new_poll fail; let t = light 15f32; let c = open_card {};
  run p 4095u64 (fun out {
    let out = attempt out (fun out fail {
      let r = open_window out p title w h fail; let screen = { by_card = give_to_card c r.window, sides = no_sides };
      events (sized 18446744073709551615u64) c t a.view a.step a.ending a.clock a.effects { shown = false, text = "", since = 0u64, count = 0u64, rate = 0u64, took = 0u64, notice = "" } screen no_hover r.input r.window
        (after_effects a.effects a.step { document = a.start, state = (a.view a.start).start, width = w, height = h, late = false, date = now {} }) fail }) (fun e { fail e.error });
    finish out }) fail;
  close_poll p }

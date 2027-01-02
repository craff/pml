// Shortcuts of the keyboard, and dialogs: a control above another one, which does nothing until the answer.
include lib.bool
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.float32
include lib.string
include lib.event
include lib.pointer
include lib.drawing
include lib.control

// The keys for which [f] gives messages are not for [c].
val on_keys : ∀s m, (key ⇒ list⟨m⟩) ⇒ control⟨s,m⟩ ⇒ control⟨s,m⟩ = fun f c {
  { start = c.start, writes = c.writes, width = c.width, height = c.height, draw = c.draw
  , react = fun t b e s {
      case e {
        Key[k] → case f k { [] → c.react t b e s | x :: l → { state = s, messages = x :: l, changed = false } }
        Move[_] → c.react t b e s | Press[_] → c.react t b e s | Release[_] → c.react t b e s
        Draw → c.react t b e s | Size[_] → c.react t b e s | Close → c.react t b e s | Paste[_] → c.react t b e s | Other → c.react t b e s } } } }
// Is it the special key [Escape] or [Enter]?
val is_escape : key ⇒ bool = fun k { case k.key { Special[Escape] → true | _ → false } }
val is_enter : key ⇒ bool = fun k { case k.key { Special[Enter] → true | _ → false } }

// The box of a dialog, in the middle of [b].
val dialog_box : ∀s m, theme ⇒ box ⇒ control⟨s,m⟩ ⇒ s ⇒ box = fun t b d s {
  let w = smallest b.width (d.width t s).wish; let h = smallest b.height (d.height t s w).wish;
  { left = middle_of b.left b.width w, top = middle_of b.top b.height h, width = w, height = h } }
// A button that was held before the dialog is not held any more when the mouse is released.
val behind : ∀s m, control⟨s,m⟩ ⇒ theme ⇒ box ⇒ event ⇒ s ⇒ s = fun c t b e s {
  case e {
    Release[_] → (c.react t b e s).state
    Key[_] → s | Move[_] → s | Press[_] → s | Draw → s | Size[_] → s | Close → s | Paste[_] → s | Other → s } }
// When [is_open], the dialog [d] is above [c]. It starts again each time.
val with_dialog : ∀s t m, bool ⇒ control⟨t,m⟩ ⇒ control⟨s,m⟩ ⇒ control⟨both⟨s,t⟩,m⟩ = fun is_open d c {
  { start = { one = c.start, two = d.start }, writes = if is_open { second_writes d.writes } else { first_writes c.writes }, width = fun t s { c.width t s.one }, height = fun t s n { c.height t s.one n }
  , draw = fun t b clip s {
      if is_open {
        let p = dialog_box t b d s.two;
        app (c.draw t b clip s.one) (pointed b clip Arrow :: drawn clip Plate[{ box = p, high = t.paper, low = t.back, border = t.border, round = 8f32 }] :: d.draw t p clip s.two)
      } else { c.draw t b clip s.one } }
  , react = fun t b e s {
      if is_open {
        let r = d.react t (dialog_box t b d s.two) e s.two;
        { state = { one = behind c t b e s.one, two = r.state }, messages = r.messages, changed = r.changed }
      } else { let r = c.react t b e s.one; { state = { one = r.state, two = d.start }, messages = r.messages, changed = r.changed } } } } }

// What is behind an open dialog sends nothing.
val dialog_law : ∀s t m, ∀d∈control⟨t,m⟩, ∀c∈control⟨s,m⟩, ∀h∈theme, ∀b∈box, ∀e∈event, ∀x∈both⟨s,t⟩,
    ((with_dialog true d c).react h b e x).messages ≡ (d.react h (dialog_box h b d x.two) e x.two).messages = fun d c h b e x {
  let p = dialog_box h b d x.two; let q = behind c h b e x.one; qed }

// A question with two answers: Enter is for the first one, and Escape for the second one.
type asked = both⟨{},both⟨{},both⟨held,held⟩⟩⟩
type answers⟨m⟩ = { yes : str ; on_yes : m ; no : str ; on_no : m }
val question : ∀m, str ⇒ answers⟨m⟩ ⇒ control⟨asked,m⟩ = fun text a {
  let m such that a : answers⟨m⟩;
  let yes : control⟨held,m⟩ = button a.yes a.on_yes; let no : control⟨held,m⟩ = button a.no a.on_no;
  on_keys (fun k { if is_enter k { a.on_yes :: [] } else { if is_escape k { a.on_no :: [] } else { [] } } })
    (margin 20u64 (above (label text) (beside space_beside (beside yes no)))) }

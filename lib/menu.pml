// Tabs, and a bar of menus above an object.
include lib.bool
include lib.option
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.float32
include lib.string
include lib.event
include lib.pointer
include lib.drawing
include lib.control
include lib.scroll
include lib.dialog

//// Texts in a row //////////////////////////////////////////////////////////

type cell = { number : uint64 ; text : str ; box : box }
// The texts are in [b], from the left. The first number is [i].
val rec cells_from : theme ⇒ box ⇒ list⟨str⟩ ⇒ uint64 ⇒ uint64 ⇒ list⟨cell⟩ = fun t b l i left {
  case l { [] → [] | s :: l →
    let n = text_width t.face s + 20u64; let r : box = { left = left, top = b.top, width = n, height = b.height };
    { number = i, text = s, box = r } :: cells_from t b l (i + 1u64) (left + n) } }
val cells : theme ⇒ box ⇒ list⟨str⟩ ⇒ list⟨cell⟩ = fun t b l { cells_from t b l 0u64 b.left }
val rec cell_at : list⟨cell⟩ ⇒ place ⇒ option⟨cell⟩ = fun l p { case l { [] → None | c :: l → if is_in c.box p { Some[c] } else { cell_at l p } } }
val rec cell_number : list⟨cell⟩ ⇒ uint64 ⇒ option⟨cell⟩ = fun l i { case l { [] → None | c :: l → if i =? c.number { Some[c] } else { cell_number l i } } }
val rec cells_width : theme ⇒ list⟨str⟩ ⇒ uint64 = fun t l { case l { [] → 0u64 | s :: l → text_width t.face s + 20u64 + cells_width t l } }
val bar_height : theme ⇒ uint64 = fun t { t.face.line + 10u64 }
// The texts are drawn on a plate of this color, if there is one.
val rec draw_cells : theme ⇒ box ⇒ (uint64 ⇒ option⟨both⟨color,color⟩⟩) ⇒ list⟨cell⟩ ⇒ list⟨drawing⟩ = fun t clip color l {
  case l { [] → [] | c :: l →
    let text = text_in t c.box clip (c.box.left + 10u64) c.text t.ink; let rest = pointed c.box clip Hand :: text :: draw_cells t clip color l;
    case color c.number { None → rest | Some[k] → drawn clip Plate[{ box = c.box, high = k.one, low = k.one, border = k.two, round = 4f32 }] :: rest } } }

//// Tabs ////////////////////////////////////////////////////////////////////

// The names of some pages, and the number of the one that is seen: another one is chosen with a click.
val tab_bar : ∀m, list⟨str⟩ ⇒ uint64 ⇒ (uint64 ⇒ m) ⇒ control⟨{},m⟩ = fun l chosen sent {
  { start = {}, writes = no_writes
  , width = fun t _ { rigid (cells_width t l) }
  , height = fun t _ _ { rigid (bar_height t) }
  , draw = fun t b clip _ {
      let line : box = { left = b.left, top = b.top + b.height - 1u64, width = b.width, height = 1u64 };
      drawn clip Plate[{ box = line, high = t.border, low = t.border, border = t.border, round = 0f32 }]
      :: draw_cells t clip (fun i { if i =? chosen { Some[{ one = t.paper, two = t.border }] } else { None } }) (cells t b l) }
  , react = fun t b e s {
      case e {
        Press[p] →
          if p.button =? 1u64 {
            case cell_at (cells t b l) p.place { None → nothing s | Some[c] → { state = s, messages = sent c.number :: [], changed = false } } } else { nothing s }
        Move[_] → nothing s | Release[_] → nothing s | Key[_] → nothing s | Draw → nothing s | Size[_] → nothing s | Close → nothing s | Paste[_] → nothing s | Other → nothing s } } } }
// One of two objects at the same place. The other one keeps what it remembers. Several pages are several [either].
val either : ∀s t m, bool ⇒ control⟨s,m⟩ ⇒ control⟨t,m⟩ ⇒ control⟨both⟨s,t⟩,m⟩ = fun is_first c d {
  { start = { one = c.start, two = d.start }, writes = if is_first { first_writes c.writes } else { second_writes d.writes }
  , width = fun t s { largest_glue (c.width t s.one) (d.width t s.two) }
  , height = fun t s n { largest_glue (c.height t s.one n) (d.height t s.two n) }
  , draw = fun t b clip s { if is_first { c.draw t b clip s.one } else { d.draw t b clip s.two } }
  , react = fun t b e s {
      if is_first { let r = c.react t b e s.one; { state = { one = r.state, two = s.two }, messages = r.messages, changed = r.changed } }
      else { let r = d.react t b e s.two; { state = { one = s.one, two = r.state }, messages = r.messages, changed = r.changed } } } } }

//// Menus ///////////////////////////////////////////////////////////////////

type menu_line⟨m⟩ = { text : str ; sent : m }
type menu⟨m⟩ = { title : str ; lines : list⟨menu_line⟨m⟩⟩ }
// The numbers of the menu that is open and of its line that is chosen, from 1: 0 is for nothing.
type menu_state = { opened : uint64 ; line : uint64 }
val no_menu : menu_state = { opened = 0u64, line = 0u64 }
val rec nth_menu : ∀m, list⟨menu⟨m⟩⟩ ⇒ uint64 ⇒ list⟨menu_line⟨m⟩⟩ = fun l i { case l { [] → [] | x :: l → if i =? 1u64 { x.lines } else { nth_menu l (i - 1u64) } } }
val rec nth_line : ∀m, list⟨menu_line⟨m⟩⟩ ⇒ uint64 ⇒ list⟨m⟩ = fun l i { case l { [] → [] | x :: l → if i =? 1u64 { x.sent :: [] } else { nth_line l (i - 1u64) } } }
val title_of : ∀m, menu⟨m⟩ ⇒ str = fun x { x.title }
val line_text : ∀m, menu_line⟨m⟩ ⇒ str = fun x { x.text }
val bar_of_menus : theme ⇒ box ⇒ box = fun t b { { left = b.left, top = b.top, width = b.width, height = smallest b.height (bar_height t) } }
val under_bar : theme ⇒ box ⇒ box = fun t b { let h = smallest b.height (bar_height t); { left = b.left, top = b.top + h, width = b.width, height = b.height - h } }
// The lines of the menu that is open, under its title.
val menu_box : theme ⇒ box ⇒ list⟨cell⟩ ⇒ uint64 ⇒ list⟨str⟩ ⇒ box = fun t b l opened texts {
  let left = case cell_number l (opened - 1u64) { None → b.left | Some[c] → c.box.left };
  { left = left, top = b.top + bar_height t, width = widest t texts + 24u64, height = count_of texts * row_of t + 8u64 } }
val lines_box : box ⇒ box = fun b { { left = b.left + 4u64, top = b.top + 4u64, width = b.width - 8u64, height = b.height - 8u64 } }
// The number of the line under the mouse, from 1, or 0.
val line_at : theme ⇒ box ⇒ place ⇒ uint64 = fun t b p {
  let h = row_of t; if 0u64 < h && is_in b p { (p.y - b.top) / h + 1u64 } else { 0u64 } }

// What an open menu does, without the object that is behind: it is closed by a choice, by Escape, or by a click elsewhere.
type menu_answer⟨m⟩ = { state : menu_state ; messages : list⟨m⟩ }
val react_menu : ∀m, list⟨menu⟨m⟩⟩ ⇒ theme ⇒ box ⇒ event ⇒ menu_state ⇒ menu_answer⟨m⟩ = fun l t b e s {
  let m such that l : list⟨menu⟨m⟩⟩;
  let titles = cells t (bar_of_menus t b) (map title_of l); let lines = nth_menu l s.opened; let texts = map line_text lines; let n = count_of lines; let last = count_of l;
  let inside = lines_box (menu_box t b titles s.opened texts);
  let stay : menu_answer⟨m⟩ = { state = s, messages = [] };
  let at : uint64 ⇒ uint64 ⇒ menu_answer⟨m⟩ = fun i j { { state = { opened = i, line = j }, messages = [] } };
  let choose : uint64 ⇒ menu_answer⟨m⟩ = fun j { { state = no_menu, messages = nth_line lines j } };
  case e {
    Move[p]  → case cell_at titles p { Some[c] → at (c.number + 1u64) (if c.number + 1u64 =? s.opened { s.line } else { 0u64 }) | None → at s.opened (line_at t inside p) }
    Press[p] →
      if p.button =? 1u64 {
        case cell_at titles p.place {
          Some[c] → if c.number + 1u64 =? s.opened { { state = no_menu, messages = [] } } else { at (c.number + 1u64) 0u64 }
          None → choose (line_at t inside p.place) } } else { stay }
    Key[k] →
      case k.key { Letter[_] → stay | Special[x] →
        case x {
          Escape → { state = no_menu, messages = [] }
          Enter  → if s.line =? 0u64 { stay } else { choose s.line }
          Down   → at s.opened (if s.line < n { s.line + 1u64 } else { 1u64 })
          Up     → at s.opened (if 1u64 < s.line { s.line - 1u64 } else { n })
          Right  → at (if s.opened < last { s.opened + 1u64 } else { 1u64 }) 0u64
          Left   → at (if 1u64 < s.opened { s.opened - 1u64 } else { last }) 0u64
          _      → stay } }
    Release[_] → stay | Draw → stay | Size[_] → stay | Close → stay | Paste[_] → stay | Other → stay } }

// A bar of menus above [c]. While a menu is open, [c] does nothing.
val with_menus : ∀s m, list⟨menu⟨m⟩⟩ ⇒ control⟨s,m⟩ ⇒ control⟨both⟨menu_state,s⟩,m⟩ = fun l c {
  let u, m such that c : control⟨u,m⟩;
  { start = { one = no_menu, two = c.start }, writes = second_writes c.writes
  , width = fun t s { largest_glue (rigid (cells_width t (map title_of l))) (c.width t s.two) }
  , height = fun t s n { sum_glue 0u64 (rigid (bar_height t)) (c.height t s.two n) }
  , draw = fun t b clip s {
      let bar = bar_of_menus t b; let titles = cells t bar (map title_of l);
      let low = app (c.draw t (under_bar t b) clip s.two) (drawn clip Plate[{ box = bar, high = t.back, low = t.back, border = t.back, round = 0f32 }]
        :: draw_cells t clip (fun i { if i + 1u64 =? s.one.opened { Some[{ one = t.chosen, two = t.chosen }] } else { None } }) titles);
      if s.one.opened =? 0u64 { low } else {
        let texts = map line_text (nth_menu l s.one.opened); let p = menu_box t b titles s.one.opened texts;
        app low (pointed (under_bar t b) clip Arrow :: pointed p clip Hand :: drawn clip Plate[{ box = p, high = t.paper, low = t.paper, border = t.border, round = 4f32 }] :: draw_rows t (lines_box p) clip texts 0u64 (s.one.line - 1u64)) } }
  , react = fun t b e s {
      let below = under_bar t b;
      if s.one.opened =? 0u64 {
        let pass : menu_state ⇒ bool ⇒ answer⟨both⟨menu_state,u⟩,m⟩ = fun k changed {
          let r = c.react t below e s.two; { state = { one = k, two = r.state }, messages = r.messages, changed = changed || r.changed } };
        case e {
          Press[p] →
            if p.button =? 1u64 {
              case cell_at (cells t (bar_of_menus t b) (map title_of l)) p.place { None → pass no_menu false | Some[x] → pass { opened = x.number + 1u64, line = 0u64 } true } }
            else { pass no_menu false }
          Move[_] → pass no_menu false | Release[_] → pass no_menu false | Key[_] → pass no_menu false | Draw → pass no_menu false
          Size[_] → pass no_menu false | Close → pass no_menu false | Paste[_] → pass no_menu false | Other → pass no_menu false }
      } else {
        let r = react_menu l t b e s.one; let same = r.state.opened =? s.one.opened && r.state.line =? s.one.line;
        { state = { one = r.state, two = behind c t below e s.two }, messages = r.messages, changed = not same } } } } }

// An open menu only sends what one of its lines says: the messages do not depend on what is behind.
val menu_law : ∀s m, ∀l∈list⟨menu⟨m⟩⟩, ∀c∈control⟨s,m⟩, ∀h∈theme, ∀b∈box, ∀e∈event, ∀x∈both⟨menu_state,s⟩, not (x.one.opened =? 0u64) ⇒
    ((with_menus l c).react h b e x).messages ≡ (react_menu l h b e x.one).messages = fun l c h b e x _ {
  let below = under_bar h b; let n = x.one.opened =? 0u64;
  if n { qed } else {
    let r = react_menu l h b e x.one; let same = r.state.opened =? x.one.opened && r.state.line =? x.one.line; let q = behind c h below e x.two; qed } }

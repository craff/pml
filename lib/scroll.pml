// A value between two others that is chosen with the mouse, a place smaller than what it shows, and a list.
include lib.bool
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.float32
include lib.string
include lib.event
include lib.drawing
include lib.control

// The value from 0 to [n] for the pixel [x], on a line of [size] pixels from the pixel [from].
val part_on : uint64 ⇒ uint64 ⇒ uint64 ⇒ uint64 ⇒ uint64 = fun n from size x {
  if 0u64 < size && not (x ≤ₛ from) { let d = smallest (x - from) size; d * (n + 1u64) / size } else { 0u64 } }
val value_on : uint64 ⇒ uint64 ⇒ uint64 ⇒ uint64 ⇒ uint64 = fun n from size x { at_most n (part_on n from size x) }
val value_law : ∀n from size x∈uint64, value_on n from size x ≤ n = fun n from size x { let k = part_on n from size x; at_most_law n k }

// Is the left button held since it was pressed in [b]? While it is, [f] gives a message for the place of the mouse.
type gripped = { gripped : bool }
val follow : ∀m, box ⇒ event ⇒ gripped ⇒ (place ⇒ m) ⇒ answer⟨gripped,m⟩ = fun b e s f {
  let stay = fun _ { { state = s, messages = [], changed = false } };
  case e {
    Press[p]   → if p.button =? 1u64 && is_in b p.place { { state = { gripped = true }, messages = f p.place :: [], changed = true } } else { stay {} }
    Move[p]    → if s.gripped { { state = s, messages = f p :: [], changed = false } } else { stay {} }
    Release[p] → if p.button =? 1u64 { { state = { gripped = false }, messages = [], changed = s.gripped } } else { stay {} }
    Key[_] → stay {} | Draw → stay {} | Size[_] → stay {} | Close → stay {} | Paste[_] → stay {} | Other → stay {} } }

//// A slider ////////////////////////////////////////////////////////////////

// The value [k] is the one of the document, from 0 to [n].
val knob_of : box ⇒ uint64 ⇒ uint64 ⇒ box = fun b n k {
  let w = if 16u64 < b.width { b.width - 16u64 } else { 0u64 }; let x = if 0u64 < n { at_most n k * w / n } else { 0u64 };
  { left = b.left + x, top = middle_of b.top b.height 16u64, width = 16u64, height = 16u64 } }
val slider_value : box ⇒ uint64 ⇒ place ⇒ uint64 = fun b n p { value_on n b.left b.width p.x }
val slider : ∀m, uint64 ⇒ uint64 ⇒ (uint64 ⇒ m) ⇒ control⟨gripped,m⟩ = fun n k sent {
  { start = { gripped = false }, writes = no_writes
  , width = fun _ _ { { least = 60u64, wish = 140u64, stretch = 1u64 } }, height = fun t _ _ { rigid (t.face.line + 6u64) }
  , draw = fun t b clip s {
      let line : box = { left = b.left, top = middle_of b.top b.height 4u64, width = b.width, height = 4u64 }; let knob = knob_of b n k;
      let full : box = { left = b.left, top = line.top, width = knob.left - b.left + 8u64, height = 4u64 }; let c = if s.gripped { t.down } else { t.up };
      drawn clip Plate[{ box = line, high = t.down, low = t.down, border = t.border, round = 2f32 }]
      :: drawn clip Plate[{ box = full, high = t.accent, low = t.accent, border = t.accent, round = 2f32 }]
      :: drawn clip Plate[{ box = knob, high = c, low = t.down, border = t.border, round = 8f32 }] :: [] }
  , react = fun _ b e s { follow b e s (fun p { sent (slider_value b n p) }) } } }
// The values that are sent are never more than [n].
val slider_law : ∀b∈box, ∀n∈uint64, ∀p∈place, slider_value b n p ≤ n = fun b n p { value_law n b.left b.width p.x }

//// A place smaller than what it shows //////////////////////////////////////

// [first] is the number of lines of pixels that are hidden above.
type rail = { first : uint64 ; held : gripped }
// The object [c] with a rail on its right when it is too high. [h] is the smallest height. The wheel moves it too.
val scrollable : ∀u m, uint64 ⇒ control⟨u,m⟩ ⇒ control⟨both⟨rail,u⟩,m⟩ = fun h c {
  let u, m such that c : control⟨u,m⟩;
  let inner_width = fun n { if 14u64 < n { n - 14u64 } else { 0u64 } };
  let total = fun t s (b:box) { (c.height t s (inner_width b.width)).wish };
  let hidden = fun t s (b:box) { let n = total t s b; if b.height < n { n - b.height } else { 0u64 } };
  let seen : box ⇒ box = fun b { { left = b.left, top = b.top, width = inner_width b.width, height = b.height } };
  let rail_box : box ⇒ box = fun b { { left = b.left + inner_width b.width + 4u64, top = b.top, width = 10u64, height = b.height } };
  let inner : theme ⇒ box ⇒ both⟨rail,u⟩ ⇒ box = fun t b s {
    { left = b.left, top = b.top - at_most (hidden t s.two b) s.one.first, width = inner_width b.width, height = largest (total t s.two b) b.height } };
  { start = { one = { first = 0u64, held = { gripped = false } }, two = c.start }, writes = second_writes c.writes
  , width = fun t s { let g = c.width t s.two; { least = g.least + 14u64, wish = g.wish + 14u64, stretch = g.stretch } }
  , height = fun _ _ _ { { least = h, wish = h, stretch = 1u64 } }
  , draw = fun t b clip s {
      let l = c.draw t (inner t b s) (common clip (seen b)) s.two; let more = hidden t s.two b;
      if more =? 0u64 { l } else {
        let r = rail_box b; let n = more + b.height; let size = largest 20u64 (if 0u64 < n { b.height * b.height / n } else { 0u64 });
        let free = if size < b.height { b.height - size } else { 0u64 }; let y = if 0u64 < more { at_most more s.one.first * free / more } else { 0u64 };
        let knob : box = { left = r.left, top = r.top + y, width = r.width, height = size }; let d = if s.one.held.gripped { t.accent } else { t.border };
        drawn clip Plate[{ box = r, high = t.down, low = t.down, border = t.down, round = 5f32 }]
        :: drawn clip Plate[{ box = knob, high = d, low = d, border = d, round = 5f32 }] :: l } }
  , react = fun t b e s {
      let more = hidden t s.two b; let first = at_most more s.one.first; let step = 3u64 * t.face.line;
      let go : uint64 ⇒ answer⟨both⟨rail,u⟩,m⟩ = fun n { { state = { one = { first = at_most more n, held = s.one.held }, two = s.two }, messages = [], changed = true } };
      let inside = fun p { is_in (seen b) p };
      // what is outside is not for the object: for it, the mouse is nowhere
      let nowhere : place = { x = b.left - 1u64, y = b.top - 1u64 };
      let pass = fun e {
        let q = follow (rail_box b) e s.one.held (fun p { value_on more b.top b.height p.y });
        let r = c.react t (inner t b s) (case e {
          Press[p]   → if inside p.place { e } else { Other }
          Release[p] → if inside p.place { e } else { Release[{ place = nowhere, button = p.button }] }
          Move[p]    → if inside p { e } else { Move[nowhere] }
          Key[_] → e | Draw → e | Size[_] → e | Close → e | Paste[_] → e | Other → e }) s.two;
        let first = case q.messages { [] → first | n :: _ → n };
        { state = { one = { first = first, held = q.state }, two = r.state }, messages = r.messages, changed = r.changed || q.changed || not (first =? s.one.first) } };
      case e {
        Press[p] →
          if p.button =? 4u64 && inside p.place { go (if step < first { first - step } else { 0u64 }) } else {
          if p.button =? 5u64 && inside p.place { go (first + step) } else { pass e } }
        Move[_] → pass e | Release[_] → pass e | Key[_] → pass e | Draw → pass e | Size[_] → pass e | Close → pass e | Paste[_] → pass e | Other → pass e } } } }

//// A list //////////////////////////////////////////////////////////////////

// The texts [l], and the number of the one that is chosen: another one is chosen with a click. It is usually in [scrollable].
val row_of : theme ⇒ uint64 = fun t { t.face.line + 6u64 }
val rec widest : theme ⇒ list⟨str⟩ ⇒ uint64 = fun t l { case l { [] → 0u64 | s :: l → largest (text_width t.face s) (widest t l) } }
val rec draw_rows : theme ⇒ box ⇒ box ⇒ list⟨str⟩ ⇒ uint64 ⇒ uint64 ⇒ list⟨drawing⟩ = fun t b clip l i chosen {
  case l { [] → [] | s :: l →
    let r : box = { left = b.left, top = b.top + i * row_of t, width = b.width, height = row_of t }; let rest = draw_rows t b clip l (i + 1u64) chosen;
    // the ones that are hidden are not drawn
    if (common clip r).height =? 0u64 { rest } else {
      let text = text_in t r clip (r.left + 6u64) s t.ink;
      if i =? chosen { drawn (common clip r) Plate[{ box = r, high = t.chosen, low = t.chosen, border = t.chosen, round = 3f32 }] :: text :: rest } else { text :: rest } } } }
val rec count_of : ∀a, list⟨a⟩ ⇒ uint64 = fun l { case l { [] → 0u64 | _ :: l → 1u64 + count_of l } }
val list_box : ∀m, list⟨str⟩ ⇒ uint64 ⇒ (uint64 ⇒ m) ⇒ control⟨{},m⟩ = fun l chosen sent {
  let n = count_of l;
  { start = {}, writes = no_writes, width = fun t _ { { least = 40u64, wish = widest t l + 12u64, stretch = 1u64 } }, height = fun t _ _ { rigid (n * row_of t) }
  , draw = fun t b clip _ { draw_rows t b clip l 0u64 chosen }
  , react = fun t b e s {
      case e {
        Press[p] → let h = row_of t; let i = if 0u64 < h { (p.place.y - b.top) / h } else { n };
          if p.button =? 1u64 && is_in b p.place && i < n { { state = s, messages = sent i :: [], changed = false } } else { nothing s }
        Move[_] → nothing s | Release[_] → nothing s | Key[_] → nothing s | Draw → nothing s | Size[_] → nothing s | Close → nothing s | Paste[_] → nothing s | Other → nothing s } } } }

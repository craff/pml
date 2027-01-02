// The objects of an interface: each one is a small machine without effects. It says its size, how it is drawn, and what it does when
// the user acts. What it remembers, for example that a button is held down, is not in the document of the program.
include lib.bool
include lib.option
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.float32
include lib.string
include lib.chars
include lib.picture
include lib.font
include lib.pointer
include lib.drawing
include lib.scene
include lib.event

// What all the objects share: the letters and the colors.
type theme = { face : face ; bold : face ; mono : face ; title : face ; ink : color ; faint : color ; back : color ; paper : color ; border : color
             ; up : color ; down : color ; hover : color ; accent : color ; chosen : color }

// The natural size is [wish]. The object can be as small as [least], and it takes what is left in proportion of [stretch].
type glue = { least : uint64 ; wish : uint64 ; stretch : uint64 }
val rigid : uint64 ⇒ glue = fun n { { least = n, wish = n, stretch = 0u64 } }

// What the clipboard and the key Tab need to know about the texts of an object. [selection] is the text that is selected, or "". The keys are for at most
// one text: [focus back enters s] moves them to the next one, or to the one before if [back]. They come from another object if [enters], and go to
// another one if [leaves]. [seen] says if they were in this object.
type focused⟨s⟩ = { state : s ; leaves : bool ; seen : bool }
type writes⟨s⟩ = { selection : s ⇒ str ; focus : bool ⇒ bool ⇒ s ⇒ focused⟨s⟩ }
val no_writes : ∀s, writes⟨s⟩ = { selection = fun _ { "" }, focus = fun _ enters s { { state = s, leaves = enters, seen = false } } }

// [changed] says if the object must be drawn again. [s] is what the object remembers, and [m] the messages for the program.
type answer⟨s,m⟩ = { state : s ; messages : list⟨m⟩ ; changed : bool }
// The height depends on the width. Nothing is drawn out of the second box.
type control⟨s,m⟩ =
  { start : s
  ; width : theme ⇒ s ⇒ glue
  ; height : theme ⇒ s ⇒ uint64 ⇒ glue
  ; draw : theme ⇒ box ⇒ box ⇒ s ⇒ list⟨drawing⟩
  ; react : theme ⇒ box ⇒ event ⇒ s ⇒ answer⟨s,m⟩
  ; writes : writes⟨s⟩ }

val nothing : ∀s m, s ⇒ answer⟨s,m⟩ = fun s { { state = s, messages = [], changed = false } }
val is_in : box ⇒ place ⇒ bool = fun b p { in_box b p.x p.y }
val drawn : box ⇒ form ⇒ drawing = fun clip f { { clip = clip, form = f } }
val pointed : box ⇒ box ⇒ pointer ⇒ drawing = fun b clip k { drawn (common clip b) Pointer[k] }
val same_bool : bool ⇒ bool ⇒ bool = fun a b { if a { b } else { not b } }
val middle_of : uint64 ⇒ uint64 ⇒ uint64 ⇒ uint64 = fun from size n { from + (if n < size { (size - n) / 2u64 } else { 0u64 }) }
// A text in the middle of the height of a box.
val text_in : theme ⇒ box ⇒ box ⇒ uint64 ⇒ str ⇒ color ⇒ drawing = fun t b clip x s c {
  drawn (common clip b) Text[{ left = x, top = middle_of b.top b.height t.face.line, face = t.face, text = s, color = c }] }

//// Texts ///////////////////////////////////////////////////////////////////

val label : ∀m, str ⇒ control⟨{},m⟩ = fun s {
  { start = {}, writes = no_writes
  , width = fun t _ { rigid (text_width t.face s + 1u64) }
  , height = fun t _ _ { rigid (t.face.line + 4u64) }
  , draw = fun t b clip _ { text_in t b clip b.left s t.ink :: [] }
  , react = fun _ _ _ s { nothing s } } }

//// Buttons /////////////////////////////////////////////////////////////////

// Is the button of the mouse held since it was pressed here, and is the mouse here?
type held = { held : bool ; above : bool }
val is_down : held ⇒ bool = fun s { s.held && s.above }
val not_held : held = { held = false, above = false }
val held_answer : ∀m, held ⇒ bool ⇒ bool ⇒ list⟨m⟩ ⇒ answer⟨held,m⟩ = fun s held above l {
  { state = { held = held, above = above }, messages = l, changed = not (same_bool s.held held && same_bool s.above above) } }
// What the left button of the mouse does: the message is sent when it is released here, after it was pressed here.
val hold : ∀m, box ⇒ event ⇒ held ⇒ m ⇒ answer⟨held,m⟩ = fun b e s sent {
  case e {
    Move[p]    → held_answer s s.held (is_in b p) []
    Press[p]   → if p.button =? 1u64 { let i = is_in b p.place; held_answer s i i [] } else { nothing s }
    Release[p] → if p.button =? 1u64 { let i = is_in b p.place; held_answer s false i (if s.held && i { sent :: [] } else { [] }) } else { nothing s }
    Key[_] → nothing s | Draw → nothing s | Size[_] → nothing s | Close → nothing s | Paste[_] → nothing s | Other → nothing s } }

val button : ∀m, str ⇒ m ⇒ control⟨held,m⟩ = fun text sent {
  { start = not_held, writes = no_writes
  , width = fun t _ { let n = text_width t.face text; { least = n + 12u64, wish = n + 28u64, stretch = 0u64 } }
  , height = fun t _ _ { rigid (t.face.line + 12u64) }
  , draw = fun t b clip s {
      let down = is_down s; let high = if down { t.down } else { if s.above { t.hover } else { t.up } };
      let low = if down { t.up } else { t.down }; let shift = if down { 1u64 } else { 0u64 };
      let inner : box = { left = b.left, top = b.top + shift, width = b.width, height = b.height };
      pointed b clip Hand :: drawn clip Plate[{ box = b, high = high, low = low, border = t.border, round = 5f32 }]
      :: text_in t inner clip (shift + middle_of b.left b.width (text_width t.face text)) text t.ink :: [] }
  , react = fun _ b e s { hold b e s sent } } }

// A mark that is there or not. The value is the one of the document, and the message must change it.
val marked : ∀m, bool ⇒ str ⇒ bool ⇒ m ⇒ control⟨held,m⟩ = fun is_round text on sent {
  { start = not_held, writes = no_writes
  , width = fun t _ { rigid (text_width t.face text + 26u64) }
  , height = fun t _ _ { rigid (t.face.line + 6u64) }
  , draw = fun t b clip s {
      let c : box = { left = b.left, top = middle_of b.top b.height 16u64, width = 16u64, height = 16u64 };
      let d : box = { left = c.left + 4u64, top = c.top + 4u64, width = 8u64, height = 8u64 };
      let full = on && not is_round;
      let in : color = if is_down s { t.down } else { if full { t.accent } else { if s.above { t.hover } else { t.paper } } };
      let mark : drawing =
        if is_round { drawn clip Plate[{ box = d, high = t.accent, low = t.accent, border = t.accent, round = 4f32 }] }
        else { text_in t c clip (c.left + 2u64) "✓" (if is_down s { t.ink } else { t.paper }) };
      let l : list⟨drawing⟩ = text_in t b clip (b.left + 24u64) text t.ink :: [];
      let l : list⟨drawing⟩ = if on { mark :: l } else { l };
      pointed b clip Hand :: drawn clip Plate[{ box = c, high = in, low = in, border = t.border, round = if is_round { 8f32 } else { 3f32 } }] :: l }
  , react = fun _ b e s { hold b e s sent } } }
val check_box : ∀m, str ⇒ bool ⇒ m ⇒ control⟨held,m⟩ = fun text on sent { marked false text on sent }
// One value among several ones.
val choice : ∀m, str ⇒ bool ⇒ m ⇒ control⟨held,m⟩ = fun text on sent { marked true text on sent }

// A button sends its message if and only if it is released after it was pressed on it.
val button_law : ∀m, ∀t∈str, ∀c∈m, ∀h∈theme, ∀b∈box, ∀p∈mouse, ∀s∈held, p.button ≡ 1u64 ⇒
  ((button t c).react h b Release[p] s).messages ≡ (if s.held && is_in b p.place { c :: [] } else { [] }) =
  fun t c h b p s _ { let i = is_in b p.place; if s.held { if i { qed } else { qed } } else { qed } }

//// Places //////////////////////////////////////////////////////////////////

type both⟨s,t⟩ = { one : s ; two : t }
val sum_glue : uint64 ⇒ glue ⇒ glue ⇒ glue = fun gap a b {
  { least = a.least + gap + b.least, wish = a.wish + gap + b.wish, stretch = a.stretch + b.stretch } }
val largest_glue : glue ⇒ glue ⇒ glue = fun a b {
  { least = largest a.least b.least, wish = largest a.wish b.wish, stretch = largest a.stretch b.stretch } }
val at_most : uint64 ⇒ uint64 ⇒ uint64 = fun n k { if k ≤ n { k } else { n } }
val at_most_law : ∀n k∈uint64, at_most n k ≤ n = fun n k { use leq_refl64 n; if k ≤ n { qed } else { qed } }
// The part of the first of two objects that share [n] pixels.
val wanted : uint64 ⇒ glue ⇒ glue ⇒ uint64 = fun n a b {
  let wish = a.wish + b.wish; let least = a.least + b.least; let stretch = a.stretch + b.stretch;
  let part = fun x y total { if 0u64 < total { x * y / total } else { 0u64 } };
  if wish ≤ n { a.wish + part (n - wish) a.stretch stretch }
  else { if n ≤ least { part n a.least least } else { a.least + part (n - least) (a.wish - a.least) (wish - least) } } }
val share : uint64 ⇒ glue ⇒ glue ⇒ uint64 = fun n a b { at_most n (wanted n a b) }
val share_law : ∀n∈uint64, ∀a b∈glue, share n a b ≤ n = fun n a b { let k = wanted n a b; at_most_law n k }

// Two boxes that share a box, with [gap] pixels between them.
val parts : uint64 ⇒ uint64 ⇒ glue ⇒ glue ⇒ { first : uint64 ; next : uint64 ; second : uint64 } = fun gap n a b {
  let n = if gap ≤ n { n - gap } else { 0u64 }; let k = share n a b; { first = k, next = k + gap, second = n - k } }
val beside_boxes : uint64 ⇒ box ⇒ glue ⇒ glue ⇒ both⟨box,box⟩ = fun gap b u v {
  let r = parts gap b.width u v;
  { one = { left = b.left, top = b.top, width = r.first, height = b.height }
  , two = { left = b.left + r.next, top = b.top, width = r.second, height = b.height } } }
val above_boxes : uint64 ⇒ box ⇒ glue ⇒ glue ⇒ both⟨box,box⟩ = fun gap b u v {
  let r = parts gap b.height u v;
  { one = { left = b.left, top = b.top, width = b.width, height = r.first }
  , two = { left = b.left, top = b.top + r.next, width = b.width, height = r.second } } }

val both_writes : ∀s t, writes⟨s⟩ ⇒ writes⟨t⟩ ⇒ writes⟨both⟨s,t⟩⟩ = fun a b {
  { selection = fun x { let u = a.selection x.one; if length u =? 0u64 { b.selection x.two } else { u } }
  , focus = fun back enters x {
      if back {
        let q = b.focus back enters x.two; let r = a.focus back q.leaves x.one; { state = { one = r.state, two = q.state }, leaves = r.leaves, seen = q.seen || r.seen }
      } else {
        let q = a.focus back enters x.one; let r = b.focus back q.leaves x.two; { state = { one = q.state, two = r.state }, leaves = r.leaves, seen = q.seen || r.seen } } } } }
// Only the first one has texts, or the second one.
val first_writes : ∀s t, writes⟨s⟩ ⇒ writes⟨both⟨s,t⟩⟩ = fun a {
  { selection = fun x { a.selection x.one }
  , focus = fun back enters x { let r = a.focus back enters x.one; { state = { one = r.state, two = x.two }, leaves = r.leaves, seen = r.seen } } } }
val second_writes : ∀s t, writes⟨t⟩ ⇒ writes⟨both⟨s,t⟩⟩ = fun a {
  { selection = fun x { a.selection x.two }
  , focus = fun back enters x { let r = a.focus back enters x.two; { state = { one = x.one, two = r.state }, leaves = r.leaves, seen = r.seen } } } }
val join_answers : ∀s t m, answer⟨s,m⟩ ⇒ answer⟨t,m⟩ ⇒ answer⟨both⟨s,t⟩,m⟩ = fun a b {
  { state = { one = a.state, two = b.state }, messages = app a.messages b.messages, changed = a.changed || b.changed } }
// The first one on the left of the second one.
val beside : ∀s t m, control⟨s,m⟩ ⇒ control⟨t,m⟩ ⇒ control⟨both⟨s,t⟩,m⟩ = fun c d {
  let cut = fun t b x y { beside_boxes 8u64 b (c.width t x) (d.width t y) };
  { start = { one = c.start, two = d.start }, writes = both_writes c.writes d.writes
  , width = fun t s { sum_glue 8u64 (c.width t s.one) (d.width t s.two) }
  , height = fun t s n {
      let r = parts 8u64 n (c.width t s.one) (d.width t s.two); largest_glue (c.height t s.one r.first) (d.height t s.two r.second) }
  , draw = fun t b clip s { let p = cut t b s.one s.two; app (c.draw t p.one clip s.one) (d.draw t p.two clip s.two) }
  , react = fun t b e s { let p = cut t b s.one s.two; join_answers (c.react t p.one e s.one) (d.react t p.two e s.two) } } }
// The first one above the second one.
val above : ∀s t m, control⟨s,m⟩ ⇒ control⟨t,m⟩ ⇒ control⟨both⟨s,t⟩,m⟩ = fun c d {
  let cut = fun t (b:box) x y { above_boxes 8u64 b (c.height t x b.width) (d.height t y b.width) };
  { start = { one = c.start, two = d.start }, writes = both_writes c.writes d.writes
  , width = fun t s { largest_glue (c.width t s.one) (d.width t s.two) }
  , height = fun t s n { sum_glue 8u64 (c.height t s.one n) (d.height t s.two n) }
  , draw = fun t b clip s { let p = cut t b s.one s.two; app (c.draw t p.one clip s.one) (d.draw t p.two clip s.two) }
  , react = fun t b e s { let p = cut t b s.one s.two; join_answers (c.react t p.one e s.one) (d.react t p.two e s.two) } } }

// An empty place that takes what is left, in a line and in a column.
val empty_place : ∀m, uint64 ⇒ uint64 ⇒ control⟨{},m⟩ = fun u v {
  { start = {}, writes = no_writes, width = fun _ _ { { least = 0u64, wish = 0u64, stretch = u } }, height = fun _ _ _ { { least = 0u64, wish = 0u64, stretch = v } }
  , draw = fun _ _ _ _ { [] }, react = fun _ _ _ s { nothing s } } }
val space_beside : ∀m, control⟨{},m⟩ = empty_place 1u64 0u64
val space_above : ∀m, control⟨{},m⟩ = empty_place 0u64 1u64
// [n] pixels around.
val margin : ∀s m, uint64 ⇒ control⟨s,m⟩ ⇒ control⟨s,m⟩ = fun n c {
  let more : glue ⇒ glue = fun g { { least = g.least + 2u64 * n, wish = g.wish + 2u64 * n, stretch = g.stretch } };
  let less = fun x { if 2u64 * n ≤ x { x - 2u64 * n } else { 0u64 } };
  let inner : box ⇒ box = fun b { { left = b.left + n, top = b.top + n, width = less b.width, height = less b.height } };
  { start = c.start, writes = c.writes, width = fun t s { more (c.width t s) }, height = fun t s k { more (c.height t s (less k)) }
  , draw = fun t b clip s { c.draw t (inner b) clip s }, react = fun t b e s { c.react t (inner b) e s } } }

//// Scenes //////////////////////////////////////////////////////////////////

// A scene takes all the place that is left. A click gives the message of the object that is seen.
// It is computed once for each square of [grain] pixels: more than 1 gives a picture at once while something moves.
// If the card draws it, the grain is 1, and the lines are smooth if the quality asks for it.
// The scene is given for a number of pixels, as it may depend on the form of the box.
type quality = { grain : pos64 ; smooth : bool }
val canvas_for : ∀m, quality ⇒ uint64 ⇒ uint64 ⇒ (uint64 ⇒ uint64 ⇒ scene⟨m⟩) ⇒ control⟨{},m⟩ = fun q w h f {
  { start = {}, writes = no_writes
  , width = fun _ _ { { least = w, wish = w, stretch = 1000u64 } }, height = fun _ _ _ { { least = h, wish = h, stretch = 1000u64 } }
  , draw = fun _ b clip _ { drawn (common clip b) Scene[{ box = b, grain = q.grain, smooth = q.smooth, scene = map_scene (fun _ { {} }) (f b.width b.height) }] :: [] }
  , react = fun _ b e s {
      case e {
        Press[p] →
          if p.button =? 1u64 && is_in b p.place {
            case click_scene (f b.width b.height) b.width b.height (p.place.x - b.left) (p.place.y - b.top) {
              None → nothing s | Some[x] → { state = s, messages = x :: [], changed = false } }
          } else { nothing s }
        Move[_] → nothing s | Release[_] → nothing s
        Key[_] → nothing s | Draw → nothing s | Size[_] → nothing s | Close → nothing s | Paste[_] → nothing s | Other → nothing s } } } }
val canvas : ∀m, pos64 ⇒ uint64 ⇒ uint64 ⇒ scene⟨m⟩ ⇒ control⟨{},m⟩ = fun grain w h l { canvas_for { grain = grain, smooth = false } w h (fun _ _ { l }) }

//// Dragging ////////////////////////////////////////////////////////////////

// The place of the mouse while the left button is held, after it was pressed here.
type grip = { held : bool ; x : uint64 ; y : uint64 }
// The same object, which also sends the moves of the mouse while it is held: the box of the object, the last place and this one. [stop] is sent at the end.
val dragged : ∀s m, (box ⇒ place ⇒ place ⇒ m) ⇒ m ⇒ control⟨s,m⟩ ⇒ control⟨both⟨grip,s⟩,m⟩ = fun send stop c {
  let free : grip = { held = false, x = 0u64, y = 0u64 };
  { start = { one = free, two = c.start }, writes = second_writes c.writes, width = fun t s { c.width t s.two }, height = fun t s n { c.height t s.two n }
  , draw = fun t b clip s { pointed b clip Grab :: c.draw t b clip s.two }
  , react = fun t b e s {
      let g = s.one; let r = c.react t b e s.two;
      let go = fun (g:grip) l { { state = { one = g, two = r.state }, messages = app r.messages l, changed = r.changed } };
      case e {
        Press[p]   → if p.button =? 1u64 && is_in b p.place { go { held = true, x = p.place.x, y = p.place.y } [] } else { go g [] }
        Release[p] → if p.button =? 1u64 && g.held { go free (stop :: []) } else { go g [] }
        Move[p]    → if g.held { go { held = true, x = p.x, y = p.y } (send b { x = g.x, y = g.y } p :: []) } else { go g [] }
        Key[_] → go g [] | Draw → go g [] | Size[_] → go g [] | Close → go g [] | Paste[_] → go g [] | Other → go g [] } } } }
// The distances to the right and down are sent, modulo 2^64.
val draggable : ∀s m, (uint64 ⇒ uint64 ⇒ m) ⇒ m ⇒ control⟨s,m⟩ ⇒ control⟨both⟨grip,s⟩,m⟩ = fun send stop c {
  dragged (fun _ (p:place) (q:place) { send (q.x - p.x) (q.y - p.y) }) stop c }

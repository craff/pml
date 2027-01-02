// A text with titles, lists, letters of several kinds, and links. Its lines are cut at the width of its place.
include lib.bool
include lib.option
include lib.list
include lib.list_proofs
include lib.uint8
include lib.uint64
include lib.uint64_proofs
include lib.float32
include lib.string
include lib.chars
include lib.event
include lib.pointer
include lib.drawing
include lib.control

// A click on a link sends its message.
type style⟨m⟩ = [ Plain ; Bold ; Mono ; Link of m ]
type span⟨m⟩ = { text : str ; style : style⟨m⟩ }
type block⟨m⟩ = [ Title of list⟨span⟨m⟩⟩ ; Lines of list⟨span⟨m⟩⟩ ; Item of list⟨span⟨m⟩⟩ ]

//// Words ///////////////////////////////////////////////////////////////////

// [space] says if there is a space before the word. Without a space, it stays with the word before.
type word⟨m⟩ = { text : str ; style : style⟨m⟩ ; space : bool }
type words_and_space⟨m⟩ = { words : list⟨word⟨m⟩⟩ ; space : bool }
// [r] is the end of the word that is read, in the opposite order. The last space is for the first word of the next span.
val rec cut_words : ∀m, style⟨m⟩ ⇒ chars ⇒ chars ⇒ bool ⇒ words_and_space⟨m⟩ = fun k l r space {
  let word = fun _ { { text = of_chars (rev r), style = k, space = space } };
  case l {
    [] → case r { [] → { words = [], space = space } | _ :: _ → { words = word {} :: [], space = false } }
    c :: l →
      if c =?₈ ' ' || c =?₈ '\n' {
        let q = cut_words k l [] true; case r { [] → q | _ :: _ → { words = word {} :: q.words, space = q.space } } }
      else { cut_words k l (c :: r) space } } }
val rec words_of : ∀m, list⟨span⟨m⟩⟩ ⇒ bool ⇒ list⟨word⟨m⟩⟩ = fun l space {
  case l { [] → [] | s :: l → let q = cut_words s.style (to_chars s.text) [] space; app q.words (words_of l q.space) } }

val face_for : ∀m, theme ⇒ bool ⇒ style⟨m⟩ ⇒ face = fun t is_title k {
  if is_title { t.title } else { case k { Plain → t.face | Bold → t.bold | Mono → t.mono | Link[_] → t.face } } }
val word_width : ∀m, theme ⇒ bool ⇒ word⟨m⟩ ⇒ uint64 = fun t is_title w { text_width (face_for t is_title w.style) w.text }

//// Lines ///////////////////////////////////////////////////////////////////

// [left] and [line] are the place of a word in its block.
type placed⟨m⟩ = { left : uint64 ; width : uint64 ; line : uint64 ; word : word⟨m⟩ }
// The width of the words that follow without a space.
val rec same_group : ∀m, (word⟨m⟩ ⇒ uint64) ⇒ list⟨word⟨m⟩⟩ ⇒ uint64 = fun size l {
  case l { [] → 0u64 | w :: l → if w.space { 0u64 } else { size w + same_group size l } } }
// [all] is the width of the lines, [gap] the one of a space, and [x] the end of the last word.
val rec place_words : ∀m, (word⟨m⟩ ⇒ uint64) ⇒ uint64 ⇒ uint64 ⇒ uint64 ⇒ uint64 ⇒ list⟨word⟨m⟩⟩ ⇒ list⟨placed⟨m⟩⟩ = fun size all gap x line l {
  case l { [] → [] | w :: l →
    let n = size w; let y = if w.space && 0u64 < x { x + gap } else { x };
    if w.space && 0u64 < x && all < y + n + same_group size l { { left = 0u64, width = n, line = line + 1u64, word = w } :: place_words size all gap n (line + 1u64) l }
    else { { left = y, width = n, line = line, word = w } :: place_words size all gap (y + n) line l } } }
// All the words are there, in the same order.
val word_of : ∀m, placed⟨m⟩ ⇒ word⟨m⟩ = fun p { p.word }
val rec place_law : ∀m, ∀size∈(word⟨m⟩ ⇒ uint64), ∀all gap x line∈uint64, ∀l∈list⟨word⟨m⟩⟩, map word_of (place_words size all gap x line l) ≡ l = fun size all gap x line l {
  case l { [] → qed | w :: l →
    let n = size w; let y = if w.space && 0u64 < x { x + gap } else { x };
    if w.space && 0u64 < x && all < y + n + same_group size l { use place_law size all gap n (line + 1u64) l; qed }
    else { use place_law size all gap (y + n) line l; qed } } }

//// Blocks //////////////////////////////////////////////////////////////////

// A block with its place in the text: [line] is the height of its lines, and [is_item] draws a mark on its left.
type laid⟨m⟩ = { left : uint64 ; top : uint64 ; line : uint64 ; is_title : bool ; is_item : bool ; words : list⟨placed⟨m⟩⟩ }
val lines_in : ∀m, list⟨placed⟨m⟩⟩ ⇒ uint64 = fun l { fold_left (fun n p { largest n (p.line + 1u64) }) 0u64 l }
val laid_height : ∀m, laid⟨m⟩ ⇒ uint64 = fun x { x.line * lines_in x.words }
val lay_block : ∀m, theme ⇒ uint64 ⇒ uint64 ⇒ block⟨m⟩ ⇒ laid⟨m⟩ = fun t width top b {
  let m such that b : block⟨m⟩;
  let go : list⟨span⟨m⟩⟩ ⇒ bool ⇒ bool ⇒ laid⟨m⟩ = fun l is_title is_item {
    let left = if is_item { 20u64 } else { 0u64 }; let f = if is_title { t.title } else { t.face }; let gap = text_width f "n n" - text_width f "nn";
    { left = left, top = top, line = f.line + 4u64, is_title = is_title, is_item = is_item
    , words = place_words (word_width t is_title) (if left < width { width - left } else { 0u64 }) gap 0u64 0u64 (words_of l false) } };
  case b { Title[l] → go l true false | Lines[l] → go l false false | Item[l] → go l false true } }
val rec lay_blocks : ∀m, theme ⇒ uint64 ⇒ uint64 ⇒ list⟨block⟨m⟩⟩ ⇒ list⟨laid⟨m⟩⟩ = fun t width top l {
  case l { [] → [] | b :: l → let x = lay_block t width top b; x :: lay_blocks t width (top + laid_height x + 8u64) l } }
val blocks_height : ∀m, list⟨laid⟨m⟩⟩ ⇒ uint64 = fun l { fold_left (fun n x { largest n (x.top + laid_height x) }) 0u64 l }

val is_link : ∀m, style⟨m⟩ ⇒ bool = fun k { case k { Link[_] → true | Plain → false | Bold → false | Mono → false } }
// The space between two words of a link is in the link. [next] are the words after [p].
val reach : ∀m, placed⟨m⟩ ⇒ list⟨placed⟨m⟩⟩ ⇒ uint64 = fun p next {
  case next { [] → p.width | q :: _ → if is_link p.word.style && is_link q.word.style && p.line =? q.line { q.left - p.left } else { p.width } } }
// The place of a word in the window, when the text is in [b].
val word_box : ∀m, box ⇒ laid⟨m⟩ ⇒ placed⟨m⟩ ⇒ list⟨placed⟨m⟩⟩ ⇒ box = fun b x p next {
  { left = b.left + x.left + p.left, top = b.top + x.top + p.line * x.line, width = reach p next, height = x.line } }
val rec draw_words : ∀m, theme ⇒ box ⇒ box ⇒ laid⟨m⟩ ⇒ list⟨placed⟨m⟩⟩ ⇒ list⟨drawing⟩ ⇒ list⟨drawing⟩ = fun t b clip x l rest {
  case l { [] → rest | p :: l →
    let rest = draw_words t b clip x l rest; let r = word_box b x p l;
    // the words that are hidden are not drawn
    if (common clip r).height =? 0u64 { rest } else {
      let f = face_for t x.is_title p.word.style; let base = if x.is_title { t.title.above } else { t.face.above };
      let text = fun c { drawn clip Text[{ left = r.left, top = r.top + 2u64 + base - f.above, face = f, text = p.word.text, color = c }] };
      case p.word.style {
        Plain → text t.ink :: rest | Bold → text t.ink :: rest
        Mono  → drawn clip Plate[{ box = r, high = t.paper, low = t.paper, border = t.paper, round = 2f32 }] :: text t.ink :: rest
        Link[_] →
          let line : box = { left = r.left, top = r.top + base + 4u64, width = r.width, height = 1u64 };
          pointed r clip Hand :: drawn clip Plate[{ box = line, high = t.accent, low = t.accent, border = t.accent, round = 0f32 }] :: text t.accent :: rest } } } }
val rec draw_blocks : ∀m, theme ⇒ box ⇒ box ⇒ list⟨laid⟨m⟩⟩ ⇒ list⟨drawing⟩ = fun t b clip l {
  case l { [] → [] | x :: l →
    let rest = draw_blocks t b clip l; let rest = draw_words t b clip x x.words rest;
    if x.is_item { drawn clip Text[{ left = b.left + 6u64, top = b.top + x.top + 2u64, face = t.face, text = "•", color = t.ink }] :: rest } else { rest } } }

// The message of the link at this place.
val rec link_in : ∀m, box ⇒ place ⇒ laid⟨m⟩ ⇒ list⟨placed⟨m⟩⟩ ⇒ list⟨m⟩ = fun b p x l {
  case l { [] → [] | q :: l →
    if is_in (word_box b x q l) p { case q.word.style { Link[s] → s :: [] | Plain → [] | Bold → [] | Mono → [] } } else { link_in b p x l } } }
val rec link_at : ∀m, box ⇒ place ⇒ list⟨laid⟨m⟩⟩ ⇒ list⟨m⟩ = fun b p l {
  case l { [] → [] | x :: l → case link_in b p x x.words { [] → link_at b p l | s :: q → s :: q } } }

// [wish] is the width of the text if there is enough place. It is usually in [scrollable].
val rich_text : ∀m, uint64 ⇒ list⟨block⟨m⟩⟩ ⇒ control⟨{},m⟩ = fun wish l {
  { start = {}, writes = no_writes, width = fun _ _ { { least = 80u64, wish = wish, stretch = 1u64 } }
  , height = fun t _ n { rigid (blocks_height (lay_blocks t n 0u64 l)) }
  , draw = fun t (b:box) clip _ { draw_blocks t b clip (lay_blocks t b.width 0u64 l) }
  , react = fun t (b:box) e s {
      case e {
        Press[p] → if p.button =? 1u64 && is_in b p.place { { state = s, messages = link_at b p.place (lay_blocks t b.width 0u64 l), changed = false } } else { nothing s }
        Move[_] → nothing s | Release[_] → nothing s | Key[_] → nothing s | Draw → nothing s | Size[_] → nothing s | Close → nothing s | Paste[_] → nothing s | Other → nothing s } } } }

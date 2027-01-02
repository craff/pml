// A tree of texts, whose lines are opened and closed.
include lib.bool
include lib.option
include lib.list
include lib.list_proofs
include lib.uint64
include lib.uint64_proofs
include lib.float32
include lib.string
include lib.event
include lib.drawing
include lib.control
include lib.scroll
include lib.rows

// The first line, what is under it, and the next lines.
type rec tree = [ End ; Line of { text : str ; opened : bool ; inside : tree ; next : tree } ]
// Where a line is.
type rec path = [ Here ; Inside of path ; Next of path ]

val rec text_at : path ⇒ tree ⇒ option⟨str⟩ = fun p x {
  case x { End → None | Line[n] → case p { Here → Some[n.text] | Inside[p] → text_at p n.inside | Next[p] → text_at p n.next } } }
val rec toggle : path ⇒ tree ⇒ tree = fun p x {
  case x { End → End | Line[n] →
    case p {
      Here      → Line[{ text = n.text, opened = not n.opened, inside = n.inside, next = n.next }]
      Inside[p] → Line[{ text = n.text, opened = n.opened, inside = toggle p n.inside, next = n.next }]
      Next[p]   → Line[{ text = n.text, opened = n.opened, inside = n.inside, next = toggle p n.next }] } } }
// A line that is opened and closed comes back to the same tree, and the texts never change.
val rec toggle_law : ∀p∈path, ∀x∈tree, toggle p (toggle p x) ≡ x = fun p x {
  case x { End → qed | Line[n] →
    case p { Here → if n.opened { qed } else { qed } | Inside[p] → use toggle_law p n.inside; qed | Next[p] → use toggle_law p n.next; qed } } }
val rec toggle_text : ∀p q∈path, ∀x∈tree, text_at q (toggle p x) ≡ text_at q x = fun p q x {
  case x { End → qed | Line[n] →
    case p {
      Here → case q { Here → qed | Inside[_] → qed | Next[_] → qed }
      Inside[p] → case q { Here → qed | Inside[q] → use toggle_text p q n.inside; qed | Next[_] → qed }
      Next[p]   → case q { Here → qed | Inside[_] → qed | Next[q] → use toggle_text p q n.next; qed } } } }

//// Lines ///////////////////////////////////////////////////////////////////

// A line that is seen. [full] says if there are lines under it.
type tree_line = { path : path ; text : str ; depth : uint64 ; full : bool ; opened : bool }
val is_empty : tree ⇒ bool = fun x { case x { End → true | Line[_] → false } }
// [from] gives the path in the whole tree.
val rec lines_from : (path ⇒ path) ⇒ uint64 ⇒ tree ⇒ list⟨tree_line⟩ = fun from depth x {
  case x { End → [] | Line[n] →
    let l = lines_from (fun p { from Next[p] }) depth n.next;
    { path = from Here, text = n.text, depth = depth, full = not (is_empty n.inside), opened = n.opened }
    :: (if n.opened { app (lines_from (fun p { from Inside[p] }) (depth + 1u64) n.inside) l } else { l }) } }
val lines_of : tree ⇒ list⟨tree_line⟩ = fun x { lines_from (fun p { p }) 0u64 x }

// The path of each line leads to its text.
val path_text : tree ⇒ tree_line ⇒ option⟨str⟩ = fun x l { text_at l.path x }
val line_text : tree_line ⇒ option⟨str⟩ = fun l { Some[l.text] }
val rec lines_from_law : ∀x∈tree, ∀from∈(path ⇒ path), ∀depth∈uint64, ∀y∈tree, (∀p∈path, text_at (from p) x ≡ text_at p y) ⇒
  map (path_text x) (lines_from from depth y) ≡ map line_text (lines_from from depth y) = fun x from depth y h {
  case y { End → qed | Line[n] →
    use h Here; let e = is_empty n.inside; let z = from Here;
    let f : path ⇒ path = fun p { from Next[p] }; let g : path ⇒ path = fun p { from Inside[p] };
    let l = lines_from f depth n.next; let m = lines_from g (depth + 1u64) n.inside;
    let k : ∀p∈path, text_at (f p) x ≡ text_at p n.next = fun p { let q = from Next[p]; use h Next[p]; qed };
    use lines_from_law x f depth n.next k;
    if n.opened {
      let k : ∀p∈path, text_at (g p) x ≡ text_at p n.inside = fun p { let q = from Inside[p]; use h Inside[p]; qed };
      use lines_from_law x g (depth + 1u64) n.inside k;
      let r = app m l; use map_app (path_text x) m l; use map_app line_text m l; qed }
    else { qed } } }
val lines_law : ∀x∈tree, map (path_text x) (lines_of x) ≡ map line_text (lines_of x) = fun x {
  let id : path ⇒ path = fun p { p }; use lines_from_law x id 0u64 x (fun p { qed }); qed }

//// The object //////////////////////////////////////////////////////////////

val rec same_path : path ⇒ path ⇒ bool = fun p q {
  case p {
    Here → case q { Here → true | Inside[_] → false | Next[_] → false }
    Inside[p] → case q { Inside[q] → same_path p q | Here → false | Next[_] → false }
    Next[p] → case q { Next[q] → same_path p q | Here → false | Inside[_] → false } } }
val rec number_of_path : list⟨tree_line⟩ ⇒ path ⇒ uint64 ⇒ uint64 = fun l p i {
  case l { [] → i | x :: l → if same_path x.path p { i } else { number_of_path l p (i + 1u64) } } }
val mark_left : tree_line ⇒ uint64 = fun x { 6u64 + 18u64 * x.depth }
val line_row : theme ⇒ tree_line ⇒ list⟨piece⟩ = fun t x {
  let k = mark_left x; let mark : piece = { left = k, width = 16u64, text = if x.full { if x.opened { "▼" } else { "▶" } } else { "" }, ends = false };
  mark :: { left = k + 18u64, width = text_width t.face x.text + 1u64, text = x.text, ends = false } :: [] }
type tree_click = [ Toggle of path ; Choose of path ]
val rec click_at : list⟨tree_line⟩ ⇒ uint64 ⇒ uint64 ⇒ tree_click = fun l i x {
  case l { [] → Choose[Here] | y :: l →
    if i =? 0u64 { let k = mark_left y; if y.full && k ≤ x && x < k + 18u64 { Toggle[y.path] } else { Choose[y.path] } } else { click_at l (i - 1u64) x } } }
// The keys Left and Right close the line that is chosen, or open it.
val key_of_line : tree_line ⇒ key ⇒ list⟨path⟩ = fun x k {
  case k.key { Letter[_] → [] | Special[s] →
    case s { Left → if x.full && x.opened { x.path :: [] } else { [] } | Right → if x.full && not x.opened { x.path :: [] } else { [] } | _ → [] } } }
val rec key_of_lines : list⟨tree_line⟩ ⇒ path ⇒ key ⇒ list⟨path⟩ = fun l p k {
  case l { [] → [] | x :: l → if same_path x.path p { key_of_line x k } else { key_of_lines l p k } } }
// A click on the mark of a line opens it or closes it, and a click on its text chooses it. It is usually in [scrolled_rows].
val tree_view : ∀m, tree ⇒ path ⇒ (tree_click ⇒ m) ⇒ control⟨listing,m⟩ = fun x chosen sent {
  let m such that sent : tree_click ⇒ m;
  let l = lines_of x; let keys : key ⇒ list⟨m⟩ = fun k { map (fun p { sent Toggle[p] }) (key_of_lines l chosen k) };
  rows_with (fun t { rows (map (line_row t) l) (number_of_path l chosen 0u64) keys (fun i x { sent (click_at l i x) }) }) }

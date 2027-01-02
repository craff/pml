// What must be painted again when the drawings of a window change: some boxes.
include lib.bool
include lib.nat
include lib.option
include lib.list
include lib.uint64
include lib.float32
include lib.string
include lib.picture
include lib.font
include lib.pointer
include lib.drawing

val same_box : box ⇒ box ⇒ bool = fun a b { a.left =? b.left && a.top =? b.top && a.width =? b.width && a.height =? b.height }
val same_color : color ⇒ color ⇒ bool = fun a b { a.red =? b.red && a.green =? b.green && a.blue =? b.blue }
val same_size : float32 ⇒ float32 ⇒ bool = fun a b { a ≤ᶠ₃₂ b && b ≤ᶠ₃₂ a }
// The files of two different fonts do not have the same number of bytes.
val same_face : face ⇒ face ⇒ bool = fun a b { same_size a.size b.size && length a.font.bytes =? length b.font.bytes }
val no_box : box = { left = 0u64, top = 0u64, width = 0u64, height = 0u64 }
val is_empty_box : box ⇒ bool = fun b { b.width =? 0u64 || b.height =? 0u64 }
val around : box ⇒ box ⇒ box = fun a b {
  if is_empty_box a { b } else { if is_empty_box b { a } else {
    let x = smallest a.left b.left; let y = smallest a.top b.top;
    { left = x, top = y, width = largest (right a) (right b) - x, height = largest (bottom a) (bottom b) - y } } } }

// Do both put the same colors? The answer is always [false] for the pictures.
val same_form : form ⇒ form ⇒ bool = fun f g {
  case f {
    Plate[p]   → case g { Plate[q] → same_box p.box q.box && same_color p.high q.high && same_color p.low q.low && same_color p.border q.border && same_size p.round q.round | _ → false }
    Text[p]    → case g { Text[q] → p.left =? q.left && p.top =? q.top && same_color p.color q.color && same_face p.face q.face && str_equal p.text q.text | _ → false }
    Hole[a]    → case g { Hole[b] → same_box a b | _ → false }
    Pointer[_] → case g { Pointer[_] → true | _ → false }
    Picture[_] → false
    Scene[_]   → false } }
// Where something is drawn.
val form_box : form ⇒ box ⇒ box = fun f clip { case f { Plate[p] → p.box | Picture[p] → p.box | Scene[s] → s.box | Hole[b] → b | Text[_] → clip | Pointer[_] → no_box } }
val drawing_box : drawing ⇒ box = fun d { common d.clip (form_box d.form d.clip) }
// One more box. The boxes have nothing in common, except when there are [room] of them: then the first one grows.
val rec add_box : nat ⇒ box ⇒ list⟨box⟩ ⇒ list⟨box⟩ = fun room b l {
  case l { [] → if is_empty_box b { [] } else { b :: [] } | c :: l →
    case room { Zero → around b c :: l | S[room] → if is_empty_box (common b c) { c :: add_box room b l } else { add_box room (around b c) l } } } }
// What is different in both lists. If one is longer, this is [all].
val rec changed_boxes : box ⇒ list⟨drawing⟩ ⇒ list⟨drawing⟩ ⇒ list⟨box⟩ ⇒ list⟨box⟩ = fun all l m found {
  case l {
    []     → case m { [] → found | _ :: _ → all :: [] }
    d :: l →
      case m { [] → all :: [] | e :: m →
        let same = same_box d.clip e.clip && same_form d.form e.form;
        let next : list⟨box⟩ = if same { found } else { add_box 8 (common all (around (drawing_box d) (drawing_box e))) found }; changed_boxes all l m next } } }

// The drawing in a picture that begins at the point [x] and [y] of the window.
val moved_box : uint64 ⇒ uint64 ⇒ box ⇒ box = fun x y b { { left = b.left - x, top = b.top - y, width = b.width, height = b.height } }
val moved_form : uint64 ⇒ uint64 ⇒ form ⇒ form = fun x y f {
  let m = moved_box x y;
  case f {
    Plate[p]   → Plate[{ box = m p.box, high = p.high, low = p.low, border = p.border, round = p.round }]
    Text[t]    → Text[{ left = t.left - x, top = t.top - y, face = t.face, text = t.text, color = t.color }]
    Picture[p] → Picture[{ box = m p.box, grain = p.grain, picture = p.picture }]
    Scene[s]   → Scene[{ box = m s.box, grain = s.grain, smooth = s.smooth, scene = s.scene }]
    Hole[b]    → Hole[m b]
    Pointer[k] → Pointer[k] } }
val moved_drawing : uint64 ⇒ uint64 ⇒ drawing ⇒ drawing = fun x y d { { clip = moved_box x y d.clip, form = moved_form x y d.form } }
// The part [b] of the window.
val rec drawings_in : box ⇒ list⟨drawing⟩ ⇒ list⟨drawing⟩ = fun b l {
  case l { [] → [] | d :: l → if is_empty_box (common b (drawing_box d)) { drawings_in b l } else { moved_drawing b.left b.top d :: drawings_in b l } } }
val paint_part : list⟨drawing⟩ ⇒ box ⇒ picture = fun l b { draw_all (drawings_in b l) b.width b.height }

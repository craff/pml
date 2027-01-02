// Scenes drawn by the graphics card, in the same pictures as lib/picture.pml.
include lib.bool
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.int32
include lib.float32
include lib.array
include lib.string
include lib.chars
include lib.text
include lib.file
include lib.shader
include lib.picture
include lib.scene
include lib.drawing

extern "lib/card.h" type card = "struct pml_card *"
extern "lib/card.h" val c_open_card : {} ⇒ꜝ card = "pml_card_open()"
extern "lib/card.h" val c_card_ready : ∀c∈card, {} ⇒ꜝ int32 = "pml_card_ready(c)"
extern "lib/card.h" val c_card_log : ∀c∈card, ∀t∈str, ∀n∈uint64, n ≤ length t ⇒ꜝ { t : same_length⟨t⟩ } = "strncpy(t, c->log, n)"
extern "lib/card.h" val c_card_name : ∀c∈card, ∀t∈str, ∀n∈uint64, n ≤ length t ⇒ n ≤ 200u64 ⇒ꜝ { t : same_length⟨t⟩ } = "strncpy(t, c->name, n)"
type numbers⟨a⟩ = array⟨uint64,a⟩
extern "lib/card.h" val c_draw : ∀c∈card, ∀t∈str, ∀width height∈uint64, ∀scale∈int32, ∀layers∈uint64, ∀vertex∈str, ∀m count∈uint64, ∀texts∈str, ∀values∈numbers⟨float32⟩,
    ∀sizes∈numbers⟨uint64⟩, 4u64 * width * height ≤ length t ⇒ m ≤ length vertex ⇒ꜝ { t : same_length⟨t⟩ ; result : int32 } =
  "pml_card_draw(c, t, width, height, scale, layers, vertex, m, count, texts, values, sizes)"

val open_card : {} ⇒ꜝ card = fun _ { c_open_card {} }
val card_works : card ⇒ꜝ bool = fun c { if c_card_ready c {} =?ᵢ₃₂ 0i32 { false } else { true } }
// Why there is no card, or what it did not accept in the last picture.
val card_message : card ⇒ꜝ str = fun c {
  let t = array_make 0u64 1999u64 0u8; let n = length t; use leq_refl64 n; let r = c_card_log c t n {}; let i = find r.t 0u64 "\x00"; part_of r.t 0u64 i }
// What draws: the name of the card, or the one of a program if the processor draws instead of a card, as "llvmpipe". It is empty if there is none.
val card_name : card ⇒ꜝ str = fun c {
  let t = array_make 0u64 199u64 0u8; let n = length t;
  if n ≤ 200u64 && card_works c { use leq_refl64 n; let r = c_card_name c t n {} {}; let i = find r.t 0u64 "\x00"; part_of r.t 0u64 i } else { "" } }

// An array of numbers with the ones of a list, or [d] if the list is empty.
val rec #loop fill_numbers : ∀a, list⟨a⟩ ⇒ uint64 ⇒ numbers⟨a⟩ ⇒ numbers⟨a⟩ = fun l i t {
  case l { [] → t | x :: l → fill_numbers l (i + 1u64) (if inside t i { array_update t i x } else { t }) } }
val floats_of : list⟨float32⟩ ⇒ numbers⟨float32⟩ = fun l { fill_numbers l 0u64 (array_make 0u64 (length_of l) 0f32) }
val sizes_of : list⟨uint64⟩ ⇒ numbers⟨uint64⟩ = fun l { fill_numbers l 0u64 (array_make 0u64 (length_of l) 0u64) }

// Zeros are added: the card takes the numbers 4 by 4.
val rec by_four : list⟨float32⟩ ⇒ list⟨float32⟩ = fun l {
  case l { a :: b :: c :: d :: l → a :: b :: c :: d :: by_four l | [] → [] | a :: [] → a :: 0f32 :: 0f32 :: 0f32 :: []
           a :: b :: [] → a :: b :: 0f32 :: 0f32 :: [] | a :: b :: c :: [] → a :: b :: c :: 0f32 :: [] } }
type object_text = { text : str ; values : list⟨float32⟩ }
val text_of : ∀m, bool ⇒ object⟨m⟩ ⇒ object_text = fun is_layered o { { text = if is_layered { force o.brush.layered } else { force o.brush.text }, values = by_four (o.brush.layout.write o.values) } }
val text_part : object_text ⇒ str = fun o { o.text }
val all_values : object_text ⇒ list⟨float32⟩ ⇒ list⟨float32⟩ = fun o l { app o.values l }
val all_sizes : object_text ⇒ list⟨uint64⟩ ⇒ list⟨uint64⟩ = fun o l { length o.text :: length_of o.values / 4u64 :: l }
// What the card draws, and if it worked. The pixels where there is nothing have 0 in their last byte.
type drawn_scene = { picture : picture ; good : bool }
// The bytes of the picture are in [t]. There are [scale] x [scale] points for each pixel.
val draw_in : card ⇒ ∀t∈str, ∀w h∈uint64, 4u64 * w * h ≤ length t ⇒ int32 ⇒ uint64 ⇒ uint64 ⇒ str ⇒ numbers⟨float32⟩ ⇒ numbers⟨uint64⟩ ⇒ꜝ drawn_scene =
  fun c t w h room scale layers count texts values sizes {
    let v = vertex_text; let m = length v; use leq_refl64 m; let r = c_draw c t w h scale layers v m count texts values sizes {} {};
    let good : bool = if r.result =?ᵢ₃₂ 0i32 { true } else { false }; { picture = { width = w, height = h, bytes = r.t }, good = good } }
// If [smooth], the card draws 4 points for each pixel, and gives their mean.
val card_scene : ∀m, card ⇒ bool ⇒ scene⟨m⟩ ⇒ uint64 ⇒ uint64 ⇒ꜝ drawn_scene = fun c smooth l w h {
  let layers = layers_of l; let objects = map (text_of (1u64 < layers)) l; let texts = concat (map text_part objects); let count = length_of objects;
  let values = floats_of (fold_right all_values objects []); let sizes = sizes_of (fold_right all_sizes objects []);
  let n = 4u64 * w * h; let t = new_bytes n; let size = length t;
  if n ≤ size { draw_in c t w h {} (if smooth { 2i32 } else { 1i32 }) layers count texts values sizes } else { { picture = { width = w, height = h, bytes = t }, good = false } } }

// The scenes of a list of drawings become pictures, if the card can draw them: it is fast, and always gives all the pixels.
val drawing_on : card ⇒ drawing ⇒ꜝ drawing = fun c d {
  case d.form {
    Scene[s] →
      if card_works c {
        let r = card_scene c s.smooth s.scene s.box.width s.box.height;
        if r.good { { clip = d.clip, form = Picture[{ box = s.box, grain = 1u64, picture = r.picture }] } } else { d }
      } else { d }
    Plate[_] → d | Text[_] → d | Picture[_] → d | Pointer[_] → d } }
val rec all_on : card ⇒ list⟨drawing⟩ ⇒ꜝ list⟨drawing⟩ = fun c l {
  case l { [] → [] | d :: l → let d = drawing_on c d; d :: all_on c l } }

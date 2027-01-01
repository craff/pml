// A shader is a function of PML that receives the operations. So the same function runs on the processor, and gives its text
// for the graphics card. It is total: it has no infinite loop and no error.
include lib.bool
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.float32
include lib.array
include lib.string
include lib.chars
include lib.float_string

// A literal of the card is never infinite, and is a number.
val is_finite : float32 ⇒ bool = fun x { 0f32 -ᶠ₃₂ f32_infinity <ᶠ₃₂ x && x <ᶠ₃₂ f32_infinity }
type finite = ∃x, x∈(float32 | is_finite x)

// The element number [i], or [d] if there is none.
val rec number_at : ∀v, v ⇒ list⟨v⟩ ⇒ uint64 ⇒ v = fun d l i {
  case l { [] → d | x :: l → if i =? 0u64 { x } else { number_at d l (i - 1u64) } } }

// How the variables go to the card: as a list, which the shader reads by numbers. The law says that each of them is read at
// its place. There are at most 1024 numbers.
type layout⟨u:ο→ο⟩ = ∃l:ι, l∈
  { size  : uint64
  ; write : ∀v, u⟨v⟩ ⇒ list⟨v⟩
  ; read  : ∀v, (uint64 ⇒ v) ⇒ u⟨v⟩
  ; law   : ∀v, ∀x∈u⟨v⟩, ∀d∈v, l.read (number_at d (l.write x)) ≡ x }

// A loop on several variables, which are a record of type [s⟨v⟩]: at most [n] steps, while a condition is true. A step receives its own
// [share], the variables, and what to do with the new ones. Nothing else gives its result, so it cannot leave the loop.
type loop_body⟨v,s:ο→ο⟩ = ∀q, (v ⇒ (v ⇒ q) ⇒ q) ⇒ s⟨v⟩ ⇒ (s⟨v⟩ ⇒ q) ⇒ q
type loop⟨v,b,p⟩ = ∀s:ο→ο, layout⟨s⟩ ⇒ uint64 ⇒ s⟨v⟩ ⇒ (s⟨v⟩ ⇒ b) ⇒ loop_body⟨v,s⟩ ⇒ (s⟨v⟩ ⇒ p) ⇒ p

// The numbers [v], the conditions [b] and the points of an object [p]. [place c d p] is the point [p] at the distance [d], from 0
// to 1, and nothing when [c] is false. [share] computes a value once, and [repeat n x f] is f (… (f x)),
// with [n] times [f].
type ops⟨v,b,p⟩ =
  { num : finite ⇒ v ; add : v ⇒ v ⇒ v ; sub : v ⇒ v ⇒ v ; mul : v ⇒ v ⇒ v ; div : v ⇒ v ⇒ v ; sqrt : v ⇒ v
  ; leq : v ⇒ v ⇒ b ; both : b ⇒ b ⇒ b ; choose : b ⇒ v ⇒ v ⇒ v
  ; repeat : uint64 ⇒ v ⇒ (v ⇒ v) ⇒ v ; share : v ⇒ (v ⇒ p) ⇒ p ; rgb : v ⇒ v ⇒ v ⇒ p
  ; place : b ⇒ v ⇒ p ⇒ p ; loop : loop⟨v,b,p⟩ }
// The color of the point (x, y), from -1 to 1. The variables that the program gives for each picture (the "uniforms") are an
// argument, of type [u⟨v⟩], usually a record: a picture cannot be drawn without them.
type shader⟨u:ο→ο⟩ = ∀v b p, ops⟨v,b,p⟩ ⇒ u⟨v⟩ ⇒ v ⇒ v ⇒ p

// No variable.
type none⟨v⟩ = {}
val no_layout : layout⟨none⟩ = { size = 0u64, write = fun _ { [] }, read = fun _ { {} }, law = fun x d { qed } }

//// On the processor ////////////////////////////////////////////////////////

// Between 0 and 1, and 0 for what is not a number.
val clamp : float32 ⇒ float32 = fun x { if 0f32 ≤ᶠ₃₂ x { if x ≤ᶠ₃₂ 1f32 { x } else { 1f32 } } else { 0f32 } }
val in_unit : float32 ⇒ bool = fun x { 0f32 ≤ᶠ₃₂ x && x ≤ᶠ₃₂ 1f32 }
val clamp_law : ∀x∈float32, in_unit (clamp x) = fun x {
  if 0f32 ≤ᶠ₃₂ x { if x ≤ᶠ₃₂ 1f32 { qed } else { qed } } else { qed } }
// The type says that all the colors can be shown, for any shader.
type unit_float = ∃x, x∈(float32 | in_unit x)
type pixel = { r : unit_float ; g : unit_float ; b : unit_float ; inside : bool ; depth : unit_float }

val rec #loop times : ∀o, sized64⟨o⟩ ⇒ float32 ⇒ (float32 ⇒ float32) ⇒ float32 = fun n x f {
  case n { 0u64 → x | m + 1u64 → times m (f x) f } }
val rec #loop run_loop : ∀s:ο→ο, ∀o, sized64⟨o⟩ ⇒ s⟨float32⟩ ⇒ (s⟨float32⟩ ⇒ bool) ⇒ loop_body⟨float32,s⟩ ⇒ s⟨float32⟩ = fun n x go f {
  case n { 0u64 → x | m + 1u64 → if go x { run_loop m (f (fun x k { k x }) x (fun y { y })) go f } else { x } } }
val run_ops : ops⟨float32,bool,pixel⟩ =
  { num = fun x { x }, add = fun x y { x +ᶠ₃₂ y }, sub = fun x y { x -ᶠ₃₂ y }, mul = fun x y { x *ᶠ₃₂ y }, div = fun x y { x /ᶠ₃₂ y }
  , sqrt = f32_sqrt, leq = fun x y { x ≤ᶠ₃₂ y }, both = fun a b { if a { b } else { false } }
  , choose = fun c x y { if c { x } else { y } }, repeat = fun n x f { times (sized n) x f }, share = fun x f { f x }
  , rgb = fun r g b { use clamp_law r; use clamp_law g; use clamp_law b; { r = clamp r, g = clamp g, b = clamp b, inside = true, depth = 0f32 } }
  , place = fun c d p { use clamp_law d; { p with inside = if c { p.inside } else { false }, depth = clamp d } }
  , loop = fun l n x go f k { k (run_loop (sized n) x go f) } }
val color_at : ∀u:ο→ο, shader⟨u⟩ ⇒ u⟨float32⟩ ⇒ float32 ⇒ float32 ⇒ pixel = fun s u x y { s run_ops u x y }

//// For the card ////////////////////////////////////////////////////////////

// The lines that come before an expression, and the number of the next variable.
type code = { lines : list⟨str⟩ ; expr : str ; next : uint64 }
type gen = uint64 ⇒ code
val rec length_of : ∀a, list⟨a⟩ ⇒ uint64 = fun l { case l { [] → 0u64 | _ :: l → 1u64 + length_of l } }
val name : str ⇒ uint64 ⇒ str = fun s n { concat (s :: decimal n :: []) }
val apply1 : str ⇒ str ⇒ gen ⇒ gen = fun a b x { fun n { let c = x n; { lines = c.lines, expr = concat (a :: c.expr :: b :: []), next = c.next } } }
val apply2 : str ⇒ str ⇒ str ⇒ gen ⇒ gen ⇒ gen = fun a o b x y { fun n {
  let c = x n; let d = y c.next; { lines = app c.lines d.lines, expr = concat (a :: c.expr :: o :: d.expr :: b :: []), next = d.next } } }
val apply3 : str ⇒ str ⇒ gen ⇒ gen ⇒ gen ⇒ gen = fun a b x y z { fun n {
  let c = x n; let d = y c.next; let e = z d.next;
  { lines = app c.lines (app d.lines e.lines), expr = concat (a :: c.expr :: ", " :: d.expr :: ", " :: e.expr :: b :: []), next = e.next } } }
val constant : str ⇒ gen = fun s { fun n { { lines = [], expr = s, next = n } } }

// Lines that put the expressions [l] in variables from the number [j]: [first] is what comes before each name.
val rec put_in : str ⇒ str ⇒ list⟨gen⟩ ⇒ uint64 ⇒ uint64 ⇒ code = fun first v l j n {
  case l {
    []     → { lines = [], expr = "", next = n }
    x :: l →
      let c = x n; let d = put_in first v l (j + 1u64) c.next;
      { lines = app c.lines (concat (first :: name v j :: " = " :: c.expr :: ";\n" :: []) :: d.lines), expr = "", next = d.next } } }
val share_text : gen ⇒ (gen ⇒ gen) ⇒ gen = fun x f { fun n {
  let c = x n; let v = name "v" c.next; let d = f (constant v) (c.next + 1u64);
  { lines = app c.lines (concat ("let " :: v :: " = " :: c.expr :: ";\n" :: []) :: d.lines), expr = d.expr, next = d.next } } }
val rec names_from : uint64 ⇒ list⟨gen⟩ ⇒ list⟨gen⟩ = fun j l { case l { [] → [] | _ :: l → constant (name "w" j) :: names_from (j + 1u64) l } }
// The new variables are all computed before they replace the other ones.
val loop_text : loop⟨gen,gen,gen⟩ = fun l k x go f rest { fun n {
  let first = n + 1u64; let start = l.write x; let c = put_in "var " "v" start first (first + length_of start);
  let state = l.read (fun i { if i < length_of start { constant (name "v" (first + i)) } else { constant "0.0" } });
  let i = name "i" n; let d = go state c.next;
  let next = fun y { fun n {
    let new = l.write y; let e = put_in "let " "w" new n (n + length_of new); let a = put_in "" "v" (names_from n new) first 0u64;
    { lines = app e.lines a.lines, expr = "", next = e.next } } };
  let b = f share_text state next d.next; let r = rest state b.next;
  let head = concat ("for (var " :: i :: " = 0u; " :: i :: " < " :: decimal (k % 4294967296u64) :: "u; " :: i :: "++) {\n" :: []);
  let stop = concat ("if (!(" :: d.expr :: ")) { break; }\n" :: []);
  { lines = app c.lines (head :: app d.lines (stop :: app b.lines ("}\n" :: r.lines))), expr = r.expr, next = r.next } } }

val text_ops : ops⟨gen,gen,gen⟩ =
  { num = fun x { constant (concat ("(" :: f32_to_string x :: "f)" :: [])) }
  , add = apply2 "(" " + " ")", sub = apply2 "(" " - " ")", mul = apply2 "(" " * " ")", div = apply2 "(" " / " ")"
  , sqrt = apply1 "sqrt(" ")", leq = apply2 "(" " <= " ")", both = apply2 "(" " && " ")"
  , choose = fun c x y { apply3 "select(" ")" y x c }
  , repeat = fun k x f { fun n {
      let c = x n; let v = name "v" c.next; let i = name "i" c.next; let d = f (constant v) (c.next + 1u64);
      let first = concat ("var " :: v :: " = " :: c.expr :: ";\n" :: []);
      let loop = concat ("for (var " :: i :: " = 0u; " :: i :: " < " :: decimal (k % 4294967296u64) :: "u; " :: i :: "++) {\n" :: []);
      let last = concat (v :: " = " :: d.expr :: ";\n}\n" :: []);
      { lines = app c.lines (first :: loop :: app d.lines (last :: [])), expr = v, next = d.next } } }
  , share = share_text, loop = loop_text
  , rgb = apply3 "rgb(" ")", place = apply3 "place(" ")" }

// A program of WebGPU for one object: one triangle covers the picture, and the shader gives the color of each point. The second
// target receives the number of the object: it says later which object is seen at each point.
val wgsl : ∀u:ο→ο, layout⟨u⟩ ⇒ shader⟨u⟩ ⇒ str = fun l s {
  let variable : uint64 ⇒ gen = fun i {
    constant (concat ("u.v[" :: decimal (i / 4u64) :: "][" :: decimal (i % 4u64) :: "]" :: [])) };
  let c = s text_ops (l.read variable) (constant "p.x") (constant "p.y") 0u64;
  let values : str = if l.size =? 0u64 { "" } else { concat (", v : array<vec4f, " :: decimal ((l.size + 3u64) / 4u64) :: ">" :: []) };
  concat ("struct variables { number : u32" :: values :: " }\n@group(0) @binding(0) var<uniform> u : variables;\n\n"
    :: "struct hit { color : vec4f, depth : f32, inside : bool }\n"
    :: "fn rgb(r : f32, g : f32, b : f32) -> hit { return hit(vec4f(clamp(vec3f(r, g, b), vec3f(0.0), vec3f(1.0)), 1.0), 0.0, true); }\n"
    :: "fn place(c : bool, d : f32, p : hit) -> hit { return hit(p.color, clamp(d, 0.0, 1.0), c && p.inside); }\n\n"
    :: "struct point { @builtin(position) at : vec4f, @location(0) p : vec2f }\n\n@vertex fn vertex(@builtin(vertex_index) i : u32) -> point {\n"
    :: "let p = vec2f(f32((i << 1u) & 2u), f32(i & 2u)) * 2.0 - 1.0;\nreturn point(vec4f(p, 0.0, 1.0), p);\n}\n\n"
    :: "struct seen { @location(0) color : vec4f, @location(1) number : u32, @builtin(frag_depth) depth : f32 }\n\n"
    :: "@fragment fn fragment(@location(0) p : vec2f) -> seen {\n"
    :: app c.lines ("let h = " :: c.expr :: ";\nif (!h.inside) { discard; }\nreturn seen(h.color, u.number, h.depth);\n}\n" :: [])) }

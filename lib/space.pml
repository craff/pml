// Solids in the space, drawn by one shader: each of them is a part of a surface of degree 1 or 2, so a ray meets it in at most two points, which
// have an exact formula. The shadows and the mirrors are more rays: each one is one more step of the same loop.
include lib.bool
include lib.option
include lib.nat
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.float32
include lib.shader
include lib.shader_row
include lib.picture
include lib.scene

type vector⟨v⟩ = { x : v ; y : v ; z : v }
// xx x^2 + yy y^2 + zz z^2 + xy x y + yz y z + zx z x + a x + b y + c z + d
type quadric⟨v⟩ = { xx : v ; yy : v ; zz : v ; xy : v ; yz : v ; zx : v ; a : v ; b : v ; c : v ; d : v }
// [mirror] is the part of the light that comes from the reflection, from 0 to 1, and [shine] is the size of the white spot.
type material⟨v⟩ = { red : v ; green : v ; blue : v ; shine : v ; mirror : v }
// The points where [surface] is zero, and where all the ones of [inside] are not positive.
type solid⟨v⟩ = { surface : quadric⟨v⟩ ; inside : list⟨quadric⟨v⟩⟩ ; material : material⟨v⟩ }
// The ray of the point (x, y) of the picture goes from [eye] in the direction ahead + x right + y up.
type camera⟨v⟩ = { eye : vector⟨v⟩ ; ahead : vector⟨v⟩ ; right : vector⟨v⟩ ; up : vector⟨v⟩ }
type space⟨v⟩ = { camera : camera⟨v⟩ ; light : vector⟨v⟩ ; solids : list⟨solid⟨v⟩⟩ }

//// The variables of the shader /////////////////////////////////////////////

val write_vector : ∀v, vector⟨v⟩ ⇒ list⟨v⟩ ⇒ list⟨v⟩ = fun u l { u.x :: u.y :: u.z :: l }
val write_quadric : ∀v, quadric⟨v⟩ ⇒ list⟨v⟩ ⇒ list⟨v⟩ = fun q l {
  q.xx :: q.yy :: q.zz :: q.xy :: q.yz :: q.zx :: q.a :: q.b :: q.c :: q.d :: l }
val write_material : ∀v, material⟨v⟩ ⇒ list⟨v⟩ ⇒ list⟨v⟩ = fun m l { m.red :: m.green :: m.blue :: m.shine :: m.mirror :: l }
val rec write_quadrics : ∀v, list⟨quadric⟨v⟩⟩ ⇒ list⟨v⟩ ⇒ list⟨v⟩ = fun q l {
  case q { [] → l | x :: q → write_quadric x (write_quadrics q l) } }
val rec write_solids : ∀v, list⟨solid⟨v⟩⟩ ⇒ list⟨v⟩ = fun s {
  case s { [] → [] | x :: s → write_quadric x.surface (write_quadrics x.inside (write_material x.material (write_solids s))) } }
val write_space : ∀v, space⟨v⟩ ⇒ list⟨v⟩ = fun s {
  let c = s.camera; write_vector c.eye (write_vector c.ahead (write_vector c.right (write_vector c.up (write_vector s.light (write_solids s.solids))))) }

// [o] is for what is missing. What is read, and the rest of the list.
type part⟨a,v⟩ = { got : a ; rest : list⟨v⟩ }
val number_of : ∀v, v ⇒ list⟨v⟩ ⇒ v = fun o l { case l { [] → o | x :: _ → x } }
val numbers_after : ∀v, list⟨v⟩ ⇒ list⟨v⟩ = fun l { case l { [] → [] | _ :: l → l } }
val read_vector : ∀v, v ⇒ list⟨v⟩ ⇒ part⟨vector⟨v⟩,v⟩ = fun o l {
  let m = numbers_after l; let n = numbers_after m; { got = { x = number_of o l, y = number_of o m, z = number_of o n }, rest = numbers_after n } }
val read_quadric : ∀v, v ⇒ list⟨v⟩ ⇒ part⟨quadric⟨v⟩,v⟩ = fun o l0 {
  let l1 = numbers_after l0; let l2 = numbers_after l1; let l3 = numbers_after l2; let l4 = numbers_after l3; let l5 = numbers_after l4; let l6 = numbers_after l5; let l7 = numbers_after l6; let l8 = numbers_after l7;
  let l9 = numbers_after l8;
  { got = { xx = number_of o l0, yy = number_of o l1, zz = number_of o l2, xy = number_of o l3, yz = number_of o l4, zx = number_of o l5, a = number_of o l6, b = number_of o l7
          , c = number_of o l8, d = number_of o l9 }, rest = numbers_after l9 } }
val read_material : ∀v, v ⇒ list⟨v⟩ ⇒ part⟨material⟨v⟩,v⟩ = fun o l0 {
  let l1 = numbers_after l0; let l2 = numbers_after l1; let l3 = numbers_after l2; let l4 = numbers_after l3;
  { got = { red = number_of o l0, green = number_of o l1, blue = number_of o l2, shine = number_of o l3, mirror = number_of o l4 }, rest = numbers_after l4 } }
val rec read_quadrics : ∀v, nat ⇒ v ⇒ list⟨v⟩ ⇒ part⟨list⟨quadric⟨v⟩⟩,v⟩ = fun n o l {
  case n { Zero → { got = [], rest = l } | S[n] → let x = read_quadric o l; let r = read_quadrics n o x.rest; { got = x.got :: r.got, rest = r.rest } } }
// The form of a scene: for each solid, its number of surfaces in [inside].
val rec read_solids : ∀v, list⟨nat⟩ ⇒ v ⇒ list⟨v⟩ ⇒ list⟨solid⟨v⟩⟩ = fun form o l {
  case form { [] → [] | n :: form →
    let s = read_quadric o l; let i = read_quadrics n o s.rest; let m = read_material o i.rest;
    { surface = s.got, inside = i.got, material = m.got } :: read_solids form o m.rest } }
val read_space : ∀v, list⟨nat⟩ ⇒ v ⇒ list⟨v⟩ ⇒ space⟨v⟩ = fun form o l {
  let eye = read_vector o l; let ahead = read_vector o eye.rest; let right = read_vector o ahead.rest; let up = read_vector o right.rest;
  let light = read_vector o up.rest;
  { camera = { eye = eye.got, ahead = ahead.got, right = right.got, up = up.got }, light = light.got, solids = read_solids form o light.rest } }

val form_of : ∀v, solid⟨v⟩ ⇒ nat = fun s { length s.inside }
val rec quadrics_law : ∀v, ∀o∈v, ∀s∈list⟨quadric⟨v⟩⟩, ∀l∈list⟨v⟩, read_quadrics (length s) o (write_quadrics s l) ≡ { got = s, rest = l } = fun o s l {
  case s { [] → qed | x :: s → use quadrics_law o s l; qed } }
val rec solids_law : ∀v, ∀o∈v, ∀s∈list⟨solid⟨v⟩⟩, read_solids (map form_of s) o (write_solids s) ≡ s = fun o s {
  case s { [] → qed | x :: s →
    set auto 1 1; use solids_law o s; use quadrics_law o x.inside (write_material x.material (write_solids s)); qed } }
// The shader receives the scene of the program.
val space_law : ∀v, ∀o∈v, ∀s∈space⟨v⟩, read_space (map form_of s.solids) o (write_space s) ≡ s = fun o s { use solids_law o s.solids; qed }

//// The rays ////////////////////////////////////////////////////////////////

// [farthest] is more than all the distances, and [tiny] is for what should be zero.
val farthest : finite = 1000000000f32
val tiny : finite = 0.000001f32

val dot : ∀v b p, ops⟨v,b,p⟩ ⇒ vector⟨v⟩ ⇒ vector⟨v⟩ ⇒ v = fun o s t { o.add (o.add (o.mul s.x t.x) (o.mul s.y t.y)) (o.mul s.z t.z) }
// s + k t
val move_vector : ∀v b p, ops⟨v,b,p⟩ ⇒ vector⟨v⟩ ⇒ v ⇒ vector⟨v⟩ ⇒ vector⟨v⟩ = fun o s k t {
  { x = o.add s.x (o.mul k t.x), y = o.add s.y (o.mul k t.y), z = o.add s.z (o.mul k t.z) } }
val choose_vector : ∀v b p, ops⟨v,b,p⟩ ⇒ b ⇒ vector⟨v⟩ ⇒ vector⟨v⟩ ⇒ vector⟨v⟩ = fun o c s t {
  { x = o.choose c s.x t.x, y = o.choose c s.y t.y, z = o.choose c s.z t.z } }
val share_vector : ∀v q, (v ⇒ (v ⇒ q) ⇒ q) ⇒ vector⟨v⟩ ⇒ (vector⟨v⟩ ⇒ q) ⇒ q = fun share s k {
  share s.x (fun x { share s.y (fun y { share s.z (fun z { k { x = x, y = y, z = z } }) }) }) }
// The derivatives of a quadric: two times the part of degree 2, and the part of degree 1.
val part_two : ∀v b p, ops⟨v,b,p⟩ ⇒ quadric⟨v⟩ ⇒ vector⟨v⟩ ⇒ vector⟨v⟩ = fun o q s {
  let two = fun x { o.add x x }; let add = o.add; let mul = o.mul;
  { x = add (add (mul (two q.xx) s.x) (mul q.xy s.y)) (mul q.zx s.z), y = add (add (mul (two q.yy) s.y) (mul q.xy s.x)) (mul q.yz s.z)
  , z = add (add (mul (two q.zz) s.z) (mul q.yz s.y)) (mul q.zx s.x) } }
val part_one : ∀v, quadric⟨v⟩ ⇒ vector⟨v⟩ = fun q { { x = q.a, y = q.b, z = q.c } }
val gradient : ∀v b p, ops⟨v,b,p⟩ ⇒ quadric⟨v⟩ ⇒ vector⟨v⟩ ⇒ vector⟨v⟩ = fun o q s { move_vector o (part_two o q s) (o.num 1f32) (part_one q) }
val value_at : ∀v b p, ops⟨v,b,p⟩ ⇒ quadric⟨v⟩ ⇒ vector⟨v⟩ ⇒ v = fun o q s {
  o.add (dot o s (move_vector o (part_one q) (o.num 0.5f32) (part_two o q s))) q.d }

// The first point that a ray meets: its distance, a normal, and the material.
type met⟨v⟩ = { t : v ; normal : vector⟨v⟩ ; material : material⟨v⟩ }
val is_inside : ∀v b p, ops⟨v,b,p⟩ ⇒ list⟨quadric⟨v⟩⟩ ⇒ vector⟨v⟩ ⇒ b ⇒ b = fun o l s c {
  fold_left (fun c q { o.both c (o.leq (value_at o q s) (o.num 0.0001f32)) }) c l }
val meet : ∀v b p q, ops⟨v,b,p⟩ ⇒ (v ⇒ (v ⇒ q) ⇒ q) ⇒ vector⟨v⟩ ⇒ vector⟨v⟩ ⇒ solid⟨v⟩ ⇒ met⟨v⟩ ⇒ (met⟨v⟩ ⇒ q) ⇒ q = fun o share from ray s m k {
  let n = o.num; let mul = o.mul; let zero = n 0f32; let q = s.surface;
  let size = fun x { o.choose (o.leq zero x) x (o.sub zero x) };
  // the value along the ray is a t^2 + b t + c
  share (mul (n 0.5f32) (dot o ray (part_two o q ray))) (fun a {
  share (dot o ray (gradient o q from)) (fun b { share (value_at o q from) (fun c {
  share (o.sub (mul b b) (mul (n 4f32) (mul a c))) (fun d {
  share (o.sqrt (o.choose (o.leq zero d) d zero)) (fun r {
  // no difference of two numbers that are almost equal
  share (mul (n -0.5f32) (o.add b (o.choose (o.leq zero b) r (o.sub zero r)))) (fun h {
  let quotient = fun x y { let bad = o.leq (size y) (n tiny); o.choose bad (n farthest) (o.div x (o.choose bad (n 1f32) y)) };
  share (quotient h a) (fun t1 { share (quotient c h) (fun t2 {
  let good = fun t { is_inside o s.inside (move_vector o from t ray) (o.both (o.leq zero d) (o.both (o.leq (n 0.0001f32) t) (o.leq t m.t))) };
  let order = o.leq t1 t2; let none = n farthest;
  share (o.choose order t1 t2) (fun u { share (o.choose order t2 t1) (fun w {
  share (o.choose (good u) u (o.choose (good w) w none)) (fun t {
  let new = o.leq t (n 100000000f32); let old = m.material; let mat = s.material;
  share (o.choose new t m.t) (fun t {
  share_vector share (choose_vector o new (gradient o q (move_vector o from t ray)) m.normal) (fun normal {
  share (o.choose new mat.red old.red) (fun red { share (o.choose new mat.green old.green) (fun green { share (o.choose new mat.blue old.blue) (fun blue {
  share (o.choose new mat.shine old.shine) (fun shine { share (o.choose new mat.mirror old.mirror) (fun mirror {
  k { t = t, normal = normal, material = { red = red, green = green, blue = blue, shine = shine, mirror = mirror } }
  }) }) }) }) }) }) }) }) }) }) }) }) }) }) }) }) }) }) }

//// Light ///////////////////////////////////////////////////////////////////

// What the user chooses for the speed of the machine: each mirror of a mirror is one more ray, and a shadow doubles their number.
type quality = { shadows : bool ; mirrors : uint64 }

// A ray, and what the picture receives. [mode] is 0 for a ray that looks for a color, 1 for one that goes to the light, 2 at the end. [waiting] is
// the color that is added if the light is seen, at the distance [limit], and [back] is the direction of the reflection. [weight] is the part
// of the color that the next rays give. [depth] is the distance of the first point, and [seen] is 1 if there is one.
type light_ray⟨v⟩ = { from : vector⟨v⟩ ; ray : vector⟨v⟩ ; back : vector⟨v⟩ ; color : vector⟨v⟩ ; waiting : vector⟨v⟩
                    ; weight : v ; limit : v ; mode : v ; depth : v ; seen : v }
val light_ray_layout : layout⟨light_ray⟩ =
  { size = 20u64
  , write = fun u { write_vector u.from (write_vector u.ray (write_vector u.back (write_vector u.color (write_vector u.waiting
      (u.weight :: u.limit :: u.mode :: u.depth :: u.seen :: []))))) }
  , read = fun f { { from = { x = f 0u64, y = f 1u64, z = f 2u64 }, ray = { x = f 3u64, y = f 4u64, z = f 5u64 }
      , back = { x = f 6u64, y = f 7u64, z = f 8u64 }, color = { x = f 9u64, y = f 10u64, z = f 11u64 }
      , waiting = { x = f 12u64, y = f 13u64, z = f 14u64 }, weight = f 15u64, limit = f 16u64, mode = f 17u64, depth = f 18u64, seen = f 19u64 } }
  , law = fun u d { qed } }

val rec meet_all : ∀v b p q, ops⟨v,b,p⟩ ⇒ (v ⇒ (v ⇒ q) ⇒ q) ⇒ vector⟨v⟩ ⇒ vector⟨v⟩ ⇒ list⟨solid⟨v⟩⟩ ⇒ met⟨v⟩ ⇒ (met⟨v⟩ ⇒ q) ⇒ q =
  fun o share from ray l m k { case l { [] → k m | s :: l → meet o share from ray s m (fun m { meet_all o share from ray l m k }) } }
val zero_vector : ∀v b p, ops⟨v,b,p⟩ ⇒ vector⟨v⟩ = fun o { let z = o.num 0f32; { x = z, y = z, z = z } }
val scale_vector : ∀v b p, ops⟨v,b,p⟩ ⇒ v ⇒ vector⟨v⟩ ⇒ vector⟨v⟩ = fun o k s { { x = o.mul k s.x, y = o.mul k s.y, z = o.mul k s.z } }
// The same direction with the length 1.
val unit_vector : ∀v b p q, ops⟨v,b,p⟩ ⇒ (v ⇒ (v ⇒ q) ⇒ q) ⇒ vector⟨v⟩ ⇒ (vector⟨v⟩ ⇒ v ⇒ q) ⇒ q = fun o share s k {
  share (o.sqrt (o.add (dot o s s) (o.num 0.00000000000000000001f32))) (fun r {
  share (o.div (o.num 1f32) r) (fun i { share_vector share (scale_vector o i s) (fun s { k s r }) }) }) }

val trace_step : ∀v b p, quality ⇒ ops⟨v,b,p⟩ ⇒ vector⟨v⟩ ⇒ list⟨solid⟨v⟩⟩ ⇒ loop_body⟨v,light_ray⟩ = fun quality o light solids share s next {
  let v, b, p such that o : ops⟨v,b,p⟩;
  let n = o.num; let add = o.add; let mul = o.mul; let zero = n 0f32; let one = n 1f32; let positive = fun x { o.choose (o.leq zero x) x zero };
  let nothing = { t = n farthest, normal = zero_vector o, material = { red = zero, green = zero, blue = zero, shine = zero, mirror = zero } };
  meet_all o share s.from s.ray solids nothing (fun (m:met⟨v⟩) {
  let hit = o.leq m.t (n 100000000f32); let mat = m.material;
  unit_vector o share m.normal (fun (normal:vector⟨v⟩) (_:v) {
  // the normal is on the side of the eye
  share (dot o normal s.ray) (fun c {
  let sign = o.choose (o.leq zero c) (n -1f32) one;
  share_vector share (scale_vector o sign normal) (fun (normal:vector⟨v⟩) {
  share_vector share (choose_vector o hit (move_vector o (move_vector o s.from m.t s.ray) (n 0.0005f32) normal) s.from) (fun (point:vector⟨v⟩) {
  unit_vector o share (move_vector o light (n -1f32) point) (fun (sun:vector⟨v⟩) (limit:v) {
  share_vector share (move_vector o s.ray (mul (n -2f32) (dot o normal s.ray)) normal) (fun (back:vector⟨v⟩) {
  share (positive (dot o normal sun)) (fun bright {
  let square = fun x { mul x x };
  share (positive (dot o back sun)) (fun spot { share (square (square spot)) (fun spot { share (square (square spot)) (fun spot {
  share (mul s.weight (o.sub one mat.mirror)) (fun keep {
  share (mul s.weight mat.mirror) (fun weight {
  let own = { x = mat.red, y = mat.green, z = mat.blue };
  let spot = mul s.weight (mul mat.shine spot); let white = { x = spot, y = spot, z = spot };
  share_vector share (move_vector o white (mul keep (mul (n 0.75f32) bright)) own) (fun (waiting:vector⟨v⟩) {
  let high = add (n 0.5f32) (mul (n 0.5f32) s.ray.y);
  let sky = { x = mul (n 0.35f32) high, y = mul (n 0.45f32) high, z = mul (n 0.7f32) (add (n 0.3f32) high) };
  share_vector share (choose_vector o hit (move_vector o s.color (mul keep (n 0.25f32)) own) (move_vector o s.color s.weight sky)) (fun (color:vector⟨v⟩) {
  let more = o.both hit (o.leq (n 0.02f32) weight); let begins = o.leq s.seen (n 0.5f32);
  let depth = o.choose (o.both begins hit) m.t s.depth; let seen = o.choose (o.both begins hit) one s.seen;
  if quality.shadows {
    let look = o.leq s.mode (n 0.5f32); let free = o.leq s.limit m.t; let two = n 2f32;
    next { from = choose_vector o look point s.from, ray = choose_vector o look sun s.back, back = choose_vector o look back s.back
         , color = choose_vector o look color (choose_vector o free (move_vector o s.color one s.waiting) s.color), waiting = waiting
         , weight = o.choose look weight s.weight, limit = limit
         , mode = o.choose look (o.choose hit one two) (o.choose (o.leq (n 0.02f32) s.weight) zero two)
         , depth = o.choose look depth s.depth, seen = o.choose look seen s.seen }
  } else {
    next { from = point, ray = back, back = back, color = choose_vector o hit (move_vector o color one waiting) color, waiting = waiting, weight = weight
         , limit = limit, mode = o.choose more zero (n 2f32), depth = depth, seen = seen }
  } }) }) }) }) }) }) }) }) }) }) }) }) }) }) }) }

// A scene whose solids have this form: [space_law] says that it is the one that the program gives.
val trace : quality ⇒ list⟨nat⟩ ⇒ uint64 ⇒ ∀v b p, ops⟨v,b,p⟩ ⇒ list⟨v⟩ ⇒ v ⇒ v ⇒ p = fun quality form rays o u x y {
  let v, b, p such that o : ops⟨v,b,p⟩; let zero = o.num 0f32; let none = zero_vector o;
  let s : space⟨v⟩ = read_space form zero u; let c = s.camera;
  unit_vector o o.share (move_vector o (move_vector o c.ahead x c.right) y c.up) (fun (ray:vector⟨v⟩) (_:v) {
  o.loop light_ray_layout rays
    { from = c.eye, ray = ray, back = ray, color = none, waiting = none, weight = o.num 1f32, limit = zero, mode = zero, depth = zero, seen = zero }
    (fun (s:light_ray⟨v⟩) { o.leq s.mode (o.num 1.5f32) }) (trace_step quality o s.light s.solids)
    (fun (s:light_ray⟨v⟩) {
      o.place (o.leq (o.num 0.5f32) s.seen) (o.sub (o.num 1f32) (o.div (o.num 1f32) (o.add (o.num 1f32) s.depth))) (o.rgb s.color.x s.color.y s.color.z) }) }) }

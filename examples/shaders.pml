// Some shaders.
include lib.bool
include lib.list
include lib.uint64
include lib.float32
include lib.shader

// A triangle with a color in each corner. The three numbers are positive inside, and their sum is 1.
val triangle : shader⟨none⟩ = fun o _ x y {
  let half = o.num 0.5f32; let zero = o.num 0f32;
  o.share (o.mul (o.add y (o.num 0.7f32)) (o.num 0.7f32)) (fun a {
  o.share (o.sub (o.mul (o.sub (o.num 1f32) a) half) (o.mul x (o.num 0.6f32))) (fun b {
  o.share (o.sub (o.sub (o.num 1f32) a) b) (fun c {
  let inside = o.both (o.leq zero a) (o.both (o.leq zero b) (o.leq zero c));
  let color = fun v { o.choose inside v (o.num 0.1f32) };
  o.rgb (color a) (color b) (color c) }) }) }) }

// The number of times that z → z² + c stays small, with the real part only. It is here to test a loop.
val bands : shader⟨none⟩ = fun o _ x y {
  let step = fun z { o.choose (o.leq z (o.num 4f32)) (o.add (o.mul z z) x) z };
  o.share (o.repeat 20u64 y step) (fun z { o.rgb (o.div z (o.num 4f32)) (o.mul z (o.num 0.2f32)) (o.num 0.3f32) }) }

// A disk. Its center and its size are given for each picture.
type disk⟨v⟩ = { cx : v ; cy : v ; size : v }
val round : shader⟨disk⟩ = fun o u x y {
  o.share (o.sub x u.cx) (fun a { o.share (o.sub y u.cy) (fun b {
  let inside = o.leq (o.add (o.mul a a) (o.mul b b)) (o.mul u.size u.size);
  let color = fun c { o.choose inside (o.num c) (o.num 0.9f32) };
  o.rgb (color 0.1f32) (color 0.4f32) (color 0.8f32) }) }) }
val disk_layout : layout⟨disk⟩ =
  { size = 3u64, write = fun u { u.cx :: u.cy :: u.size :: [] }, read = fun f { { cx = f 0u64, cy = f 1u64, size = f 2u64 } }
  , law = fun u d { qed } }

// Movement of 1024 bodies attracted by each other, from a program of the Computer Language
// Benchmarks Game which is in Sandmark (https://github.com/ocaml-bench/sandmark). There are at most
// 64 tasks.
include lib.nat
include lib.bool
include lib.uint64
include lib.array
include lib.uint64_order
include lib.uint64_rec
include lib.vector
include lib.vector_par
include lib.float64
include lib.float_string
include lib.string_print

type body = { x : float64 ; y : float64 ; z : float64 ; vx : float64 ; vy : float64 ; vz : float64 ; m : float64 }
type speed = { vx : float64 ; vy : float64 ; vz : float64 }
val last : uint64 = 1023u64
type system = vector⟨body,last⟩

val dt : float64 = 0.01f64
// The new speed of the body [b], after the attraction of the bodies [k], …, 0 except [i].
val rec #loop attract : ∀o, system ⇒ uint64 ⇒ body ⇒ ∀k∈sized64⟨o⟩, k.int ≤ last
    ⇒ float64 ⇒ float64 ⇒ float64 ⇒ speed = fun s i b k h vx vy vz {
  let j = k.int;
  let c = vector_get last s j;
  let dx = b.x -ᶠ c.x; let dy = b.y -ᶠ c.y; let dz = b.z -ᶠ c.z;
  let d = dx *ᶠ dx +ᶠ dy *ᶠ dy +ᶠ dz *ᶠ dz;
  let mag = if i =? j { 0f64 } else { dt /ᶠ (d *ᶠ f64_sqrt d) };
  let vx = vx -ᶠ dx *ᶠ c.m *ᶠ mag;
  let vy = vy -ᶠ dy *ᶠ c.m *ᶠ mag;
  let vz = vz -ᶠ dz *ᶠ c.m *ᶠ mag;
  case k {
    0u64     → { vx = vx, vy = vy, vz = vz }
    p + 1u64 → use pred_leq j last {} {}; attract s i b p {} vx vy vz
  }
}
val advance : system ⇒ system = fun s {
  use leq_refl64 last;
  par_init 6 last (fun i {
    let b = vector_get last s i;
    let v = attract s i b (sized last) {} b.vx b.vy b.vz;
    { x = b.x +ᶠ dt *ᶠ v.vx, y = b.y +ᶠ dt *ᶠ v.vy, z = b.z +ᶠ dt *ᶠ v.vz,
      vx = v.vx, vy = v.vy, vz = v.vz, m = b.m } })
}
val rec steps : nat ⇒ system ⇒ system = fun n s { case n { Zero → s | S[n] → steps n (advance s) } }
val start : system = vector_init last (fun i {
  let r : uint64 ⇒ float64 = fun k {
    f64_of_u64 (((i + 1u64) * 7919u64 + k * 104729u64) * (i + k + 3u64) % 100003u64) /ᶠ 10000f64 };
  { x = r 0u64, y = r 1u64, z = r 2u64, vx = r 3u64, vy = r 4u64, vz = r 5u64, m = r 6u64 } })
val total : (upto⟨last⟩ ⇒ float64) ⇒ float64 = fun f {
  down last (fun i s { s +ᶠ f i }) (sized last) {} 0f64 }
close last attract steps start sized
val main : {} =
  let s = steps 20 start;
  let result = total (fun i { let b = vector_get last s i;
    b.x +ᶠ b.y +ᶠ b.z +ᶠ b.m *ᶠ (b.vx *ᶠ b.vx +ᶠ b.vy *ᶠ b.vy +ᶠ b.vz *ᶠ b.vz) });
  print_str (f64_to_hexa result); print "\n"

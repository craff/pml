// Movement of the planets, attracted by each other.
include lib.bool
include lib.nat
include lib.list
include lib.uint64
include lib.uint64_rec
include lib.float64

type body = { x : float64 ; y : float64 ; z : float64 ; vx : float64 ; vy : float64 ; vz : float64 ; m : float64 }

val year : float64 = 365.24f64
val mass : float64 = 4f64 *ᶠ 3.141592653589793f64 *ᶠ 3.141592653589793f64

val sun : body = {
  x = 0f64, y = 0f64, z = 0f64, vx = 0f64 *ᶠ year, vy = 0f64 *ᶠ year, vz = 0f64 *ᶠ year, m = 1f64 *ᶠ mass
}
val jupiter : body = {
  x = 4.84143144246472090e+00f64, y = -1.16032004402742839e+00f64, z = -1.03622044471123109e-01f64, vx = 1.66007664274403694e-03f64 *ᶠ year, vy = 7.69901118419740425e-03f64 *ᶠ year, vz = -6.90460016972063023e-05f64 *ᶠ year, m = 9.54791938424326609e-04f64 *ᶠ mass
}
val saturn : body = {
  x = 8.34336671824457987e+00f64, y = 4.12479856412430479e+00f64, z = -4.03523417114321381e-01f64, vx = -2.76742510726862411e-03f64 *ᶠ year, vy = 4.99852801234917238e-03f64 *ᶠ year, vz = 2.30417297573763929e-05f64 *ᶠ year, m = 2.85885980666130812e-04f64 *ᶠ mass
}
val uranus : body = {
  x = 1.28943695621391310e+01f64, y = -1.51111514016986312e+01f64, z = -2.23307578892655734e-01f64, vx = 2.96460137564761618e-03f64 *ᶠ year, vy = 2.37847173959480950e-03f64 *ᶠ year, vz = -2.96589568540237556e-05f64 *ᶠ year, m = 4.36624404335156298e-05f64 *ᶠ mass
}
val neptune : body = {
  x = 1.53796971148509165e+01f64, y = -2.59193146099879641e+01f64, z = 1.79258772950371181e-01f64, vx = 2.68067772490389322e-03f64 *ᶠ year, vy = 1.62824170038242295e-03f64 *ᶠ year, vz = -9.51592254519715870e-05f64 *ᶠ year, m = 5.15138902046611451e-05f64 *ᶠ mass
}
val bodies : list⟨body⟩ = sun :: jupiter :: saturn :: uranus :: neptune :: []

// Attraction between a body and the next ones.
val rec attract : float64 ⇒ body ⇒ list⟨body⟩ ⇒ { b : body ; l : list⟨body⟩ } = fun dt b l {
  case l {
    []     → { b = b, l = [] }
    c :: l →
      let dx = b.x -ᶠ c.x; let dy = b.y -ᶠ c.y; let dz = b.z -ᶠ c.z;
      let d = dx *ᶠ dx +ᶠ dy *ᶠ dy +ᶠ dz *ᶠ dz;
      let mag = dt /ᶠ (d *ᶠ f64_sqrt d);
      let b1 : body = { x = b.x, y = b.y, z = b.z, m = b.m, vx = b.vx -ᶠ dx *ᶠ c.m *ᶠ mag,
                        vy = b.vy -ᶠ dy *ᶠ c.m *ᶠ mag, vz = b.vz -ᶠ dz *ᶠ c.m *ᶠ mag };
      let c1 : body = { x = c.x, y = c.y, z = c.z, m = c.m, vx = c.vx +ᶠ dx *ᶠ b.m *ᶠ mag,
                        vy = c.vy +ᶠ dy *ᶠ b.m *ᶠ mag, vz = c.vz +ᶠ dz *ᶠ b.m *ᶠ mag };
      let r = attract dt b1 l;
      { b = r.b, l = c1 :: r.l }
  }
}
val move : float64 ⇒ body ⇒ body = fun dt b {
  { x = b.x +ᶠ dt *ᶠ b.vx, y = b.y +ᶠ dt *ᶠ b.vy, z = b.z +ᶠ dt *ᶠ b.vz,
    vx = b.vx, vy = b.vy, vz = b.vz, m = b.m }
}
val rec advance : nat ⇒ float64 ⇒ list⟨body⟩ ⇒ list⟨body⟩ = fun n dt l {
  case n {
    Zero → []
    S[n] → case l {
      []     → []
      b :: l → let r = attract dt b l; move dt r.b :: advance n dt r.l
    }
  }
}
val rec #loop steps : ∀o, sized64⟨o⟩ ⇒ list⟨body⟩ ⇒ list⟨body⟩ = fun d l {
  case d { 0u64 → l | p + 1u64 → steps p (advance 5 0.01f64 l) }
}
val rec potential : body ⇒ list⟨body⟩ ⇒ float64 ⇒ float64 = fun b l e {
  case l {
    []     → e
    c :: l →
      let dx = b.x -ᶠ c.x; let dy = b.y -ᶠ c.y; let dz = b.z -ᶠ c.z;
      potential b l (e -ᶠ b.m *ᶠ c.m /ᶠ f64_sqrt (dx *ᶠ dx +ᶠ dy *ᶠ dy +ᶠ dz *ᶠ dz))
  }
}
val rec energy : list⟨body⟩ ⇒ float64 ⇒ float64 = fun l e {
  case l {
    []     → e
    b :: l →
      let v2 = b.vx *ᶠ b.vx +ᶠ b.vy *ᶠ b.vy +ᶠ b.vz *ᶠ b.vz;
      energy l (potential b l (e +ᶠ 0.5f64 *ᶠ b.m *ᶠ v2))
  }
}
val rec sum : (body ⇒ float64) ⇒ list⟨body⟩ ⇒ float64 ⇒ float64 = fun f l s {
  case l { [] → s | b :: l → sum f l (s +ᶠ f b *ᶠ b.m) }
}
// The total momentum is zero.
val start : list⟨body⟩ ⇒ list⟨body⟩ = fun l {
  case l {
    []      → []
    b :: l1 →
      { x = b.x, y = b.y, z = b.z, m = b.m,
        vx = f64_opp (sum (fun b { b.vx }) l 0f64) /ᶠ mass,
        vy = f64_opp (sum (fun b { b.vy }) l 0f64) /ᶠ mass,
        vz = f64_opp (sum (fun b { b.vz }) l 0f64) /ᶠ mass } :: l1
  }
}
val print_digit : uint64 ⇒ {} = fun d {
  if d < 5u64 {
    if d < 2u64 { if d =? 0u64 { print "0" } else { print "1" } }
    else { if d =? 2u64 { print "2" } else { if d =? 3u64 { print "3" } else { print "4" } } }
  } else {
    if d < 7u64 { if d =? 5u64 { print "5" } else { print "6" } }
    else { if d =? 7u64 { print "7" } else { if d =? 8u64 { print "8" } else { print "9" } } }
  }
}
val rec print_digits : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ {} = fun k n {
  case k {
    0u64 → {}
    k + 1u64 →
      if 10u64 ≤ n { print_digits k (n / 10u64) } else { {} };
      print_digit (n % 10u64)
  }
}
close bodies attract advance steps potential energy sum start print_digits print_digit sized
val main : {} =
  let l = steps (sized 1000000u64) (start bodies);
  print_digits (sized 20u64) (f64_to_u64 (f64_opp (energy l 0f64) *ᶠ 1e15f64)); print "\n"

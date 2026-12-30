type body = { mutable x : float; mutable y : float; mutable z : float
            ; mutable vx : float; mutable vy : float; mutable vz : float; m : float }
let last = 1023
let dt = 0.01
let bodies = Array.init (last+1) (fun i ->
  let r k = float (((i + 1) * 7919 + k * 104729) * (i + k + 3) mod 100003) /. 10000. in
  { x = r 0; y = r 1; z = r 2; vx = r 3; vy = r 4; vz = r 5; m = r 6 })
let attract i =
  let b = bodies.(i) in
  let vx = ref b.vx and vy = ref b.vy and vz = ref b.vz in
  for j = last downto 0 do
    if i <> j then begin
      let c = bodies.(j) in
      let dx = b.x -. c.x and dy = b.y -. c.y and dz = b.z -. c.z in
      let d = dx *. dx +. dy *. dy +. dz *. dz in
      let mag = dt /. (d *. sqrt d) in
      vx := !vx -. dx *. c.m *. mag;
      vy := !vy -. dy *. c.m *. mag;
      vz := !vz -. dz *. c.m *. mag
    end
  done;
  b.vx <- !vx; b.vy <- !vy; b.vz <- !vz
let _ = Pool.run (fun () ->
  for _ = 1 to 20 do
    Pool.iter (last+1) 16 attract;
    Array.iter (fun b -> b.x <- b.x +. dt *. b.vx; b.y <- b.y +. dt *. b.vy; b.z <- b.z +. dt *. b.vz)
      bodies
  done;
  let s = ref 0. in
  for i = last downto 0 do
    let b = bodies.(i) in
    s := !s +. (b.x +. b.y +. b.z +. b.m *. (b.vx *. b.vx +. b.vy *. b.vy +. b.vz *. b.vz))
  done;
  Printf.printf "%h\n" !s)

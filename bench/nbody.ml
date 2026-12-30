type body = { x : float; y : float; z : float; vx : float; vy : float; vz : float; m : float }
let year = 365.24
let mass = 4. *. 3.141592653589793 *. 3.141592653589793
let bodies = [
  { x = 0.; y = 0.; z = 0.; vx = 0. *. year; vy = 0. *. year; vz = 0. *. year; m = 1. *. mass };
  { x = 4.84143144246472090e+00; y = (-1.16032004402742839e+00); z = (-1.03622044471123109e-01); vx = 1.66007664274403694e-03 *. year; vy = 7.69901118419740425e-03 *. year; vz = (-6.90460016972063023e-05) *. year; m = 9.54791938424326609e-04 *. mass };
  { x = 8.34336671824457987e+00; y = 4.12479856412430479e+00; z = (-4.03523417114321381e-01); vx = (-2.76742510726862411e-03) *. year; vy = 4.99852801234917238e-03 *. year; vz = 2.30417297573763929e-05 *. year; m = 2.85885980666130812e-04 *. mass };
  { x = 1.28943695621391310e+01; y = (-1.51111514016986312e+01); z = (-2.23307578892655734e-01); vx = 2.96460137564761618e-03 *. year; vy = 2.37847173959480950e-03 *. year; vz = (-2.96589568540237556e-05) *. year; m = 4.36624404335156298e-05 *. mass };
  { x = 1.53796971148509165e+01; y = (-2.59193146099879641e+01); z = 1.79258772950371181e-01; vx = 2.68067772490389322e-03 *. year; vy = 1.62824170038242295e-03 *. year; vz = (-9.51592254519715870e-05) *. year; m = 5.15138902046611451e-05 *. mass };
]
(* attraction between a body and the next ones *)
let rec attract dt b l = match l with
  | []     -> (b, [])
  | c :: l ->
     let dx = b.x -. c.x and dy = b.y -. c.y and dz = b.z -. c.z in
     let d = dx *. dx +. dy *. dy +. dz *. dz in
     let mag = dt /. (d *. sqrt d) in
     let b' = { b with vx = b.vx -. dx *. c.m *. mag; vy = b.vy -. dy *. c.m *. mag
                     ; vz = b.vz -. dz *. c.m *. mag } in
     let c = { c with vx = c.vx +. dx *. b.m *. mag; vy = c.vy +. dy *. b.m *. mag
                    ; vz = c.vz +. dz *. b.m *. mag } in
     let (b, l) = attract dt b' l in (b, c :: l)
let move dt b = { b with x = b.x +. dt *. b.vx; y = b.y +. dt *. b.vy; z = b.z +. dt *. b.vz }
let rec advance dt l = match l with
  | []     -> []
  | b :: l -> let (b, l) = attract dt b l in let b = move dt b in b :: advance dt l
let rec steps n l = if n = 0 then l else steps (n-1) (advance 0.01 l)
let rec potential b l e = match l with
  | []     -> e
  | c :: l ->
     let dx = b.x -. c.x and dy = b.y -. c.y and dz = b.z -. c.z in
     potential b l (e -. b.m *. c.m /. sqrt (dx *. dx +. dy *. dy +. dz *. dz))
let rec energy l e = match l with
  | []     -> e
  | b :: l ->
     energy l (potential b l (e +. 0.5 *. b.m *. (b.vx *. b.vx +. b.vy *. b.vy +. b.vz *. b.vz)))
let sum f l = List.fold_left (fun s b -> s +. f b *. b.m) 0. l
let start = match bodies with
  | []     -> []
  | b :: l -> { b with vx = -. sum (fun b -> b.vx) bodies /. mass; vy = -. sum (fun b -> b.vy) bodies /. mass
                     ; vz = -. sum (fun b -> b.vz) bodies /. mass } :: l
let () = Printf.printf "%d\n" (int_of_float (-. energy (steps 1000000 start) 0. *. 1e15))

let last = 1999
let rec escape n cr ci zr zi t =
  if n = 0 then 1 else
    let zi = 2. *. zr *. zi +. ci in
    let zr = t +. cr in
    let tr = zr *. zr and ti = zi *. zi in
    if tr +. ti <= 4. then escape (n-1) cr ci zr zi (tr -. ti) else 0
let row y =
  let half = float (last + 1) /. 2. in
  let ci = float y /. half -. 1. in
  let acc = ref 0 in
  for x = last downto 0 do acc := !acc + escape 50 (float x /. half -. 1.5) ci 0. 0. 0. done;
  !acc
let _ = Pool.run (fun () ->
  Printf.printf "%d\n" (Array.fold_left (+) 0 (Pool.init (last+1) 10 row)))

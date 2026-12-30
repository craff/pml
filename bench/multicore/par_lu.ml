let size = 1200
let a = Array.init (size * size) (fun p ->
  let i = p / size and j = p mod size in
  let x = float ((i * i * 7919 + j * 7907 + i * j) mod 1000) /. 10. +. 1. in
  if i = j then x +. 1000. else x)
let step k = Pool.iter (size - k - 1) ((size - k + 30) / 32) (fun i ->
  let row = (k + 1 + i) * size in
  let f = a.(row + k) /. a.(k * size + k) in
  for j = k + 1 to size - 1 do a.(row + j) <- a.(row + j) -. f *. a.(k * size + j) done;
  a.(row + k) <- f)
let _ = Pool.run (fun () ->
  for k = 0 to size - 2 do step k done;
  let s = ref 0. in
  for p = size * size - 1 downto 0 do s := !s +. a.(p) done;
  Printf.printf "%h\n" !s)

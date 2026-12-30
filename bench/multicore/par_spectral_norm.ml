let last = 1999
let a i j = 1. /. float ((i + j) * (i + j + 1) / 2 + i + 1)
let mult u = Pool.init (last+1) 50 (fun i ->
  let s = ref 0. in for j = last downto 0 do s := !s +. a i j *. u.(j) done; !s)
let mult_t u = Pool.init (last+1) 50 (fun i ->
  let s = ref 0. in for j = last downto 0 do s := !s +. a j i *. u.(j) done; !s)
let dot u v = let s = ref 0. in for i = last downto 0 do s := !s +. u.(i) *. v.(i) done; !s
let rec steps n u v =
  if n = 0 then (u, v) else let v = mult_t (mult u) in steps (n-1) (mult_t (mult v)) v
let _ = Pool.run (fun () ->
  let (u, v) = steps 10 (Array.make (last+1) 1.) [||] in
  Printf.printf "%h\n" (sqrt (dot u v /. dot v v)))

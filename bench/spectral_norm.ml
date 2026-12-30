let size = 1000
let a i j = 1. /. float ((i + j) * (i + j + 1) / 2 + i + 1)
let mult v = Array.init size (fun i ->
  let s = ref 0. in for j = 0 to size - 1 do s := !s +. a i j *. v.(j) done; !s)
let mult_t v = Array.init size (fun i ->
  let s = ref 0. in for j = 0 to size - 1 do s := !s +. a j i *. v.(j) done; !s)
let dot u v = let s = ref 0. in for i = 0 to size - 1 do s := !s +. u.(i) *. v.(i) done; !s
let rec steps n u v = if n = 0 then (u, v) else
  let v = mult_t (mult u) in steps (n-1) (mult_t (mult v)) v
let () =
  let (u, v) = steps 10 (Array.make size 1.) [||] in
  Printf.printf "%d\n" (int_of_float (sqrt (dot u v /. dot v v) *. 1e15))

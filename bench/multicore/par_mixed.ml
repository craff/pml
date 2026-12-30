(* Two kinds of tasks: half of them allocate small trees, and the others only compute. *)
type tree = Leaf | Node of { l : tree; r : tree }
let rec make d =
  if d = 0 then Node { l = Leaf; r = Leaf } else
    let r = make (d-1) in Node { l = make (d-1); r }
let rec count t = match t with Leaf -> 0 | Node c -> count c.l + count c.r + 1
let rec trees k d = if k = 0 then count (make d) else trees (k-1) d + trees (k-1) d
let rec spin n x = if n = 0 then x else spin (n-1) ((x * 1103515245 + 12345) land 2147483647)
let job i = if i mod 2 = 0 then trees 12 8 else spin 20000000 i
(* The tasks from i to i + 2^p - 1. *)
let rec jobs p i =
  if p = 0 then job i else
    let half = 1 lsl (p-1) in
    let x = Pool.fork (fun () -> jobs (p-1) i) in
    let y = jobs (p-1) (i + half) in
    (Pool.join x * 31 + y) mod 1099511627776
let rec print_digits n = if n > 0 then (print_digits (n / 2); print_int (n mod 2))
let _ = Pool.run (fun () -> print_digits (jobs 6 0); print_newline ())

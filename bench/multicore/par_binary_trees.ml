type tree = Leaf | Node of { l : tree; r : tree }
let rec make d =
  if d = 0 then Node { l = Leaf; r = Leaf } else
    let r = make (d-1) in Node { l = make (d-1); r }
let rec count t = match t with Leaf -> 0 | Node c -> count c.l + count c.r + 1
let rec trees k d = if k = 0 then count (make d) else trees (k-1) d + trees (k-1) d
let rec par_trees p k d =
  if p = 0 || k = 0 then trees k d else
    let x = Pool.fork (fun () -> par_trees (p-1) (k-1) d) in
    let y = par_trees (p-1) (k-1) d in
    Pool.join x + y
let rec all d k acc =
  if d = 0 then acc else
    all (d-1) (k+1) ((acc * 31 + par_trees 5 k (d-1)) mod 1099511627776)
let rec print_digits n = if n > 0 then (print_digits (n / 2); print_int (n mod 2))
let _ = Pool.run (fun () ->
  let long = make 20 in
  let n = all 20 2 0 in
  print_digits (n + count long); print_newline ())

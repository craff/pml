(* A task builds a large search tree that stays, while the others allocate small trees. *)
type tree = Leaf | Node of { l : tree; r : tree }
let rec make d =
  if d = 0 then Node { l = Leaf; r = Leaf } else
    let r = make (d-1) in Node { l = make (d-1); r }
let rec count t = match t with Leaf -> 0 | Node c -> count c.l + count c.r + 1
let rec trees k d = if k = 0 then count (make d) else trees (k-1) d + trees (k-1) d
type search = Empty | Key of { less : search; key : int; more : search }
let rec insert t k = match t with
  | Empty -> Key { less = Empty; key = k; more = Empty }
  | Key n -> if k < n.key then Key { n with less = insert n.less k } else
             if n.key < k then Key { n with more = insert n.more k } else t
let rec fill n x t =
  if n = 0 then t else fill (n-1) ((x * 1103515245 + 12345) land 2147483647) (insert t x)
let rec hash t acc = match t with
  | Empty -> acc
  | Key n -> hash n.more ((hash n.less acc * 31 + n.key) mod 1099511627776)
let job i = if i = 15 then hash (fill 200000 1 Empty) 0 else trees 14 8
(* The tasks from i to i + 2^p - 1. *)
let rec jobs p i =
  if p = 0 then job i else
    let half = 1 lsl (p-1) in
    let x = Pool.fork (fun () -> jobs (p-1) i) in
    let y = jobs (p-1) (i + half) in
    (Pool.join x * 31 + y) mod 1099511627776
let rec print_digits n = if n > 0 then (print_digits (n / 2); print_int (n mod 2))
let _ = Pool.run (fun () -> print_digits (jobs 4 0); print_newline ())

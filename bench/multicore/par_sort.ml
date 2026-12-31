(* Each list is split and merged by one thread, as in bench/par_sort.pml. *)
let[@tail_mod_cons] rec merge (l1 : int list) l2 = match l1 with
  | [] -> l2
  | x1::r1 ->
     match l2 with
     | [] -> l1
     | x2::r2 -> if x1 <= x2 then x1 :: merge r1 l2 else x2 :: merge l1 r2
let rec split l left right = match l with
  | [] -> (left, right)
  | x::l -> split l (x::right) left
let rec msort k l = if k = 0 then l else
  let (left, right) = split l [] [] in
  merge (msort (k-1) left) (msort (k-1) right)
let rec par_sort d k l = if d = 0 || k = 0 then msort k l else
  let (left, right) = split l [] [] in
  let left = Pool.fork (fun () -> par_sort (d-1) (k-1) left) in
  let right = par_sort (d-1) (k-1) right in
  merge (Pool.join left) right

let rec gen k (x, l) =
  if k = 0 then ((x * 1103515245 + 12345) mod 2147483648, x :: l)
  else gen (k-1) (gen (k-1) (x, l))
let rec hash l acc = match l with
  | [] -> acc
  | x::l -> hash l ((acc * 31 + x) mod 1099511627776)
let rec print_digits n =
  if n <> 0 then (print_digits (n / 2); print_string (if n mod 2 = 0 then "0" else "1"))
let rec loop n l acc = if n = 0 then acc else loop (n-1) l (hash (par_sort 6 20 l) acc)
let _ = Pool.run (fun () ->
  print_digits (loop 3 (snd (gen 20 (1, []))) 0); print_newline ())

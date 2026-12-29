let rec safe q d l = match l with
  | [] -> true
  | x::l -> q <> x && q <> x + d && q + d <> x && safe q (d + 1) l
let rec add_queen q f l acc =
  if q = 0 then acc else add_queen (q-1) f l (if safe q 1 l then acc + f (q::l) else acc)
let rec count n k l = if k = 0 then 1 else add_queen n (count n (k-1)) l 0
let rec start q n l acc =
  if q = 0 then acc else
    start (q-1) n l (if safe q 1 l then Pool.fork (fun () -> count n (n-2) (q::l)) :: acc else acc)
let rec start_all q n acc = if q = 0 then acc else start_all (q-1) n (start n n [q] acc)
let rec print_digits n = if n > 0 then (print_digits (n / 2); print_int (n mod 2))
let _ = Pool.run (fun () ->
  let tasks = start_all 13 13 [] in
  print_digits (List.fold_left (fun acc t -> acc + Pool.join t) 0 tasks); print_newline ())

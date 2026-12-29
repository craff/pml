let rec safe q d l = match l with
  | [] -> true
  | x::l -> q <> x && q <> x + d && q + d <> x && safe q (d + 1) l
let rec add_queens q l acc =
  if q = 0 then acc else add_queens (q-1) l (if safe q 1 l then (q::l) :: acc else acc)
let rec extend n acc ls = match ls with
  | [] -> acc
  | l::ls -> extend n (add_queens n l acc) ls
let rec find n k = if k = 0 then [[]] else extend n [] (find n (k-1))
let rec print_digits n = if n > 0 then (print_digits (n / 2); print_int (n mod 2))
let _ = print_digits (List.length (find 13 13)); print_newline ()

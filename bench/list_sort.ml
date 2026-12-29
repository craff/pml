(* The sort of the standard library. *)
let sort (l : int list) = List.sort (fun (x : int) y -> compare x y) l

let rec gen k (x, l) =
  if k = 0 then ((x * 1103515245 + 12345) mod 2147483648, x :: l)
  else gen (k-1) (gen (k-1) (x, l))
let rec hash l acc = match l with
  | [] -> acc
  | x::l -> hash l ((acc * 31 + x) mod 1099511627776)
let rec print_digits n =
  if n <> 0 then (print_digits (n / 2); print_string (if n mod 2 = 0 then "0" else "1"))
let rec loop n l acc = if n = 0 then acc else loop (n-1) l (hash (sort l) acc)
let _ = print_digits (loop 3 (snd (gen 20 (1, []))) 0); print_newline ()

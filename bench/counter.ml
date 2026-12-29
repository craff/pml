type nat = Z | S of nat
let rec of_int n = if n = 0 then Z else S (of_int (n-1))
let rec incr l = match l with
  | [] -> [true]
  | b::l -> if b then false :: incr l else true :: l
let rec pow2 n f x = match n with Z -> f x | S p -> pow2 p f (pow2 p f x)
let print_bit b = if b then print_string "1" else print_string "0"
let _ = List.iter print_bit (pow2 (of_int 23) incr []); print_string "\n"

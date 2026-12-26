type nat = Z | S of nat
let rec of_int n = if n = 0 then Z else S (of_int (n-1))
let rec map f l = match l with [] -> [] | x::l -> let y = f x in y :: map f l
let rec append l m = match l with [] -> m | x::l -> x :: append l m
let rec fold_left f acc l = match l with [] -> acc | x::l -> fold_left f (f acc x) l
let xor a b = if a then not b else b
let rec all n = match n with
  | Z -> [[]]
  | S p -> let l = all p in append (map (fun x -> true::x) l) (map (fun x -> false::x) l)
let parity l = fold_left xor false l
let _ =
  let b = fold_left (fun acc l -> xor acc (parity l)) true (all (of_int 20)) in
  if b then print_string "true\n" else print_string "false\n"

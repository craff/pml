type nat = Z | S of nat
let rec of_int n = if n = 0 then Z else S (of_int (n-1))
let rec add n m = match n with Z -> m | S p -> S (add p m)
type cmp = Ls | Eq | Gr
let rec compare n m = match n with
  | Z -> (match m with Z -> Eq | S _ -> Ls)
  | S n -> (match m with Z -> Gr | S m -> compare n m)
let leq n m = match compare n m with Ls -> true | Eq -> true | Gr -> false
let xor a b = if a then not b else b
let rec fold_left f acc l = match l with [] -> acc | x::l -> fold_left f (f acc x) l
let rec pow2 n f x = match n with Z -> f x | S p -> pow2 p f (pow2 p f x)
let parity l b = fold_left xor b l
let rec double n m = match n with Z -> m | S p -> double p (add m m)
let l = pow2 (of_int 12) (fun l -> true :: false :: l) [true]
let n = double (of_int 12) (S Z)
let m = double (of_int 12) (S Z)
let _ =
  let b = pow2 (of_int 14) (fun b -> if leq n m then parity l b else b) true in
  if b then print_string "true\n" else print_string "false\n"

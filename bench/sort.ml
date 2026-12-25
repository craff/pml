type nat = Z | S of nat
let rec of_int n = if n = 0 then Z else S (of_int (n-1))
let rec add n m = match n with Z -> m | S p -> S (add p m)
let rec mul n m = match n with Z -> Z | S p -> add m (mul p m)
let rec leq n m = match n, m with Z, _ -> true | _, Z -> false | S n, S m -> leq n m
type either = InL of nat | InR of nat
let rec sub_aux n m = match n with
  | Z -> InL Z
  | S n' ->
     match m with
     | Z -> InR n'
     | S m' -> match sub_aux n' m' with InL r -> InL (S r) | InR d -> InR d
let sub_size n m = match m with S m' -> sub_aux n m' | Z -> assert false
let rec modulo n m = match sub_size n m with
  | InL r -> r
  | InR n' -> match n' with Z -> Z | S _ -> modulo n' m
let rec print n = match n with Z -> print_string "0" | S p -> print_string "S"; print p
let rec insert leq x l = match l with
  | [] -> [x]
  | y::l' -> if leq x y then x :: l else y :: insert leq x l'
let rec isort leq l = match l with [] -> [] | x::l -> insert leq x (isort leq l)
let rec fold_left f acc l = match l with [] -> acc | x::l -> fold_left f (f acc x) l
let sum l = fold_left add Z l
let rec gen n x = match n with
  | Z -> [] | S p -> x :: gen p (modulo (add (mul x (of_int 17)) (of_int 11)) (of_int 101))
let rec loop n l acc = match n with
  | Z -> acc | S p -> loop p l (modulo (add acc (sum (isort leq l))) (of_int 7))
let _ = print (loop (of_int 100) (gen (of_int 400) (S Z)) Z); print_newline ()

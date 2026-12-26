type nat = Z | S of nat
let rec add n m = match n with Z -> m | S p -> S (add p m)
let rec mul n m = match n with Z -> Z | S p -> add m (mul p m)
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
let rec fact n = match n with Z -> S Z | S p -> mul n (fact p)
let rec of_int n = if n = 0 then Z else S (of_int (n-1))
let rec print n = match n with Z -> print_string "0" | S p -> print_string "S"; print p
let rec loop n acc = match n with
  | Z -> acc
  | S p -> loop p (modulo (add (fact (of_int 8)) acc) (of_int 7))
let _ = print (loop (of_int 100) Z); print_newline ()

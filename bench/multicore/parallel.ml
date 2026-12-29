type nat = Z | S of nat
let rec of_int n = if n = 0 then Z else S (of_int (n-1))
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
let rec down n acc = match n with Z -> acc | S p -> down p (S acc)
let rec leaves n = match n with Z -> S Z | S p -> down (leaves p) (leaves p)
let size7 n = modulo n (of_int 7)
let rec seq m n = match n with
  | Z -> size7 (leaves m) | S p -> down (seq m p) (seq m p)
let rec par m d n = match d with
  | Z   -> seq m n
  | S d ->
     match n with
     | Z   -> seq m n
     | S p ->
        let a = Pool.fork (fun () -> par m d p) in
        let b = par m d p in
        down (Pool.join a) b
let _ = Pool.run (fun () ->
  print (size7 (par (of_int 10) (of_int 6) (of_int 17))); print_newline ())

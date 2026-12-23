type nat = Z | S of nat
let rec of_int n = if n = 0 then Z else S (of_int (n-1))
let rec pow2 n f x = match n with Z -> f x | S p -> pow2 p f (pow2 p f x)
let times f x = pow2 (of_int 20) f x

type natbin = B0 of natbin | B1 of natbin | Zero
let b1 = B1 Zero
let rec succ n = match n with
  | Zero -> b1 | B0 p -> B1 p | B1 p -> B0 (succ p)
let rec pred n = match n with
  | Zero -> assert false
  | B0 p -> B1 (pred p)
  | B1 p -> match p with Zero -> Zero | B0 _ -> B0 p | B1 _ -> B0 p
let double n = match n with
  | Zero -> Zero | B0 p -> B0 (B0 p) | B1 p -> B0 (B1 p)
type carry = CZero | COne
let rec add_aux carry n m = match carry with
  | CZero ->
     (match n with
      | Zero -> m
      | B0 p -> (match m with
                 | Zero -> n
                 | B0 q -> double (add_aux CZero p q)
                 | B1 q -> B1 (add_aux CZero p q))
      | B1 p -> (match m with
                 | Zero -> n
                 | B0 q -> B1 (add_aux CZero p q)
                 | B1 q -> double (add_aux COne p q)))
  | COne ->
     (match n with
      | Zero -> succ m
      | B0 p -> (match m with
                 | Zero -> succ n
                 | B0 q -> B1 (add_aux CZero p q)
                 | B1 q -> double (add_aux COne p q))
      | B1 p -> (match m with
                 | Zero -> succ n
                 | B0 q -> double (add_aux COne p q)
                 | B1 q -> B1 (add_aux COne p q)))
let add n m = add_aux CZero n m
let rec mul n m = match n with
  | Zero -> Zero
  | B0 p -> double (mul p m)
  | B1 p -> add m (double (mul p m))
let rec fact n = match n with
  | Zero -> b1
  | B0 _ -> mul n (fact (pred n))
  | B1 _ -> mul n (fact (pred n))
let rec print_nat n = match n with
  | Zero -> ()
  | B0 p -> print_nat p; print_string "0"
  | B1 p -> print_nat p; print_string "1"
let dble = double
let n10 = dble (succ (dble (dble (succ (dble Zero)))))
let n20 = dble n10
let n30 = add n10 n20
let n50 = add n20 n30
let n100 = dble n50
let n1000 = mul n10 n100
let _ = print_nat (fact n10); print_string "\n"
let _ = print_nat (fact n20); print_string "\n"
let _ = print_nat (fact n30); print_string "\n"
let _ = print_nat (fact n50); print_string "\n"
let _ = print_nat (fact n100); print_string "\n"
let _ = print_nat (fact n1000); print_string "\n"

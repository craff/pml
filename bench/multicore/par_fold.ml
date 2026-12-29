let rec fold op f k size a =
  if k = 0 then f a else
    let half = size / 2 in
    op (fold op f (k-1) half a) (fold op f (k-1) half (a + half))
let rec par_fold d op f k size a =
  if d = 0 || k = 0 then fold op f k size a else
    let half = size / 2 in
    let x = Pool.fork (fun () -> par_fold (d-1) op f (k-1) half a) in
    let y = par_fold (d-1) op f (k-1) half (a + half) in
    op (Pool.join x) y

let rec collatz x acc =
  if x <= 1 then acc
  else if x mod 2 = 0 then collatz (x / 2) (acc + 1)
  else collatz (3 * x + 1) (acc + 1)
let rec print_digits n =
  if n <> 0 then (print_digits (n / 2); print_string (if n mod 2 = 0 then "0" else "1"))
let _ = Pool.run (fun () ->
  print_digits (par_fold 8 (+) (fun x -> collatz x 0) 22 4194304 1); print_newline ())

(* Merge the elements of a from i to m and from j to n in b, from the index k. *)
let rec merge (a : int array) i m j n b k =
  if i < m && (j = n || a.(i) <= a.(j))
  then (b.(k) <- a.(i); merge a (i+1) m j n b (k+1))
  else if j < n then (b.(k) <- a.(j); merge a i m (j+1) n b (k+1))
(* First index from i to m where the element is not smaller than x. *)
let rec lower (a : int array) x i m =
  if i >= m then i else
    let c = (i + m) / 2 in
    if a.(c) < x then lower a x (c+1) m else lower a x i c
(* The same, the element is greater than x. *)
let rec upper (a : int array) x i m =
  if i >= m then i else
    let c = (i + m) / 2 in
    if a.(c) <= x then upper a x (c+1) m else upper a x i c
let rec par_merge d a i m j n b k =
  if d = 0 || m - i + n - j < 2 then merge a i m j n b k else
    let (c, e) =
      if m - i >= n - j then let c = (i + m) / 2 in (c, lower a a.(c) j n)
      else let e = (j + n) / 2 in (upper a a.(e) i m, e) in
    let x = Pool.fork (fun () -> par_merge (d-1) a i c j e b k) in
    par_merge (d-1) a c m e n b (k + c - i + e - j);
    Pool.join x

(* Sort the elements of a from i to j. The result is in b if to_b. *)
let rec sort a b i j to_b =
  if j - i < 2 then (if to_b && i < j then b.(i) <- a.(i)) else
    let m = (i + j) / 2 in
    sort a b i m (not to_b); sort a b m j (not to_b);
    if to_b then merge a i m m j b i else merge b i m m j a i
let rec par_sort d a b i j to_b =
  if d = 0 then sort a b i j to_b else
    let m = (i + j) / 2 in
    let x = Pool.fork (fun () -> par_sort (d-1) a b i m (not to_b)) in
    par_sort (d-1) a b m j (not to_b);
    Pool.join x;
    if to_b then par_merge d a i m m j b i else par_merge d b i m m j a i

let size = 4194304
let gen x = Array.init size (fun i ->
  Int64.(to_int (unsigned_rem (mul (of_int (i * i + x)) 7654321L) 4194301L)))
let rec print_digits n =
  if n <> 0 then (print_digits (n / 2); print_string (if n mod 2 = 0 then "0" else "1"))
let rec loop n x acc = if n = 0 then acc else
  let t = gen x in
  par_sort 6 t (Array.make size 0) 0 size false;
  loop (n-1) (x + 1234)
    (Array.fold_left (fun acc x -> (acc * 31 + x) mod 1099511627776) acc t)
let _ = Pool.run (fun () -> print_digits (loop 3 1 0); print_newline ())

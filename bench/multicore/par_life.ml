let last = 1023
let dead = Array.make (last+1) 0
let three (r : int array) j =
  (if j = 0 then 0 else r.(j-1)) + r.(j) + (if j < last then r.(j+1) else 0)
let next_row above r below =
  Array.init (last+1) (fun j ->
    let n = three above j + three r j + three below j in
    if n = 3 then 1 else if n = 4 then r.(j) else 0)
let next t =
  Pool.init (last+1) 16 (fun i ->
    let above = if i = 0 then dead else t.(i-1) in
    let below = if i < last then t.(i+1) else dead in
    next_row above t.(i) below)
let rec generations n t = if n = 0 then t else generations (n-1) (next t)

let start = Array.init (last+1) (fun i -> Array.init (last+1) (fun j ->
  if (i * i * 7 + j * j * 3 + i * j) mod 11 <= 3 then 1 else 0))
let hash x =
  let acc = ref 0 in
  for i = last downto 0 do
    for j = last downto 0 do acc := (!acc * 31 + x.(i).(j)) mod 1099511627776 done
  done;
  !acc
let rec print_digits n =
  if n <> 0 then (print_digits (n / 2); print_string (if n mod 2 = 0 then "0" else "1"))
let _ = Pool.run (fun () -> print_digits (hash (generations 100 start)); print_newline ())

let last = 799
let start = Array.init (last+1) (fun i -> Array.init (last+1) (fun j ->
  if i = j then 0 else
    let x = (i * i * 7919 + j * 7907 + i * j) mod 200 in
    if x < 100 then x + 1 else 1000000))
let step k t =
  let through : int array = t.(k) in
  Pool.init (last+1) 40 (fun i ->
    let r : int array = t.(i) in
    let d = r.(k) in
    Array.init (last+1) (fun j ->
      let x = r.(j) and y = d + through.(j) in if y < x then y else x))
let rec paths k t = let t = step k t in if k = 0 then t else paths (k-1) t
let hash x =
  let acc = ref 0 in
  for i = last downto 0 do
    for j = last downto 0 do acc := (!acc * 31 + x.(i).(j)) mod 1099511627776 done
  done;
  !acc
let rec print_digits n =
  if n <> 0 then (print_digits (n / 2); print_string (if n mod 2 = 0 then "0" else "1"))
let _ = Pool.run (fun () -> print_digits (hash (paths last start)); print_newline ())

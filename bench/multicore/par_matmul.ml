let last = 499
let make seed =
  Array.init (last+1) (fun i -> Array.init (last+1) (fun j -> ((i * 31 + j) * seed) mod 101))
let rec dot y r j k acc =
  if k < 0 then acc else dot y r j (k-1) (acc + r.(k) * y.(k).(j))
let product x y =
  Pool.init (last+1) 10 (fun i -> let r = x.(i) in Array.init (last+1) (fun j -> dot y r j last 0))
let hash x =
  let acc = ref 0 in
  for i = last downto 0 do
    for j = last downto 0 do acc := (!acc * 31 + x.(i).(j)) mod 1099511627776 done
  done;
  !acc
let rec print_digits n =
  if n <> 0 then (print_digits (n / 2); print_string (if n mod 2 = 0 then "0" else "1"))
let _ = Pool.run (fun () ->
  print_digits (hash (product (make 7) (make 13))); print_newline ())

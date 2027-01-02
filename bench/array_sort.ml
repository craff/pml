let rec print_digits n =
  if n <> 0 then
    (print_digits (n lsr 1); print_char (if n land 1 = 0 then '0' else '1'))
let cmp (x : int) (y : int) = if x < y then -1 else if x = y then 0 else 1
let _ =
  let acc = ref 0 and x = ref 7654321 in
  for _ = 1 to 10 do
    let t = Array.init 1000000 (fun i -> (i * !x + 7 * (i / 3)) mod 1000003) in
    Array.stable_sort cmp t;
    Array.iter (fun y -> acc := (!acc * 31 + y) land 1099511627775) t;
    x := !x + 1234
  done;
  print_digits !acc; print_newline ()

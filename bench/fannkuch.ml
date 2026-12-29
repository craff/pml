let size = 10
let p = Array.init size (fun i -> i)
let q = Array.make size 0
let max = ref 0 and sum = ref 0 and even = ref true
let rec flips count =
  let x = q.(0) in
  if x = 0 then count else
    begin
      for i = 0 to (x + 1) / 2 - 1 do
        let y = q.(i) in q.(i) <- q.(x - i); q.(x - i) <- y
      done;
      flips (count + 1)
    end
let visit () =
  for i = 0 to size - 1 do q.(i) <- p.(i) done;
  let n = flips 0 in
  if n > !max then max := n;
  sum := if !even then !sum + n else !sum - n;
  even := not !even
let rec perms d =
  if d = 0 then visit () else
    for _ = 0 to d do
      perms (d - 1);
      let x = p.(0) in
      for i = 0 to d - 1 do p.(i) <- p.(i + 1) done;
      p.(d) <- x
    done
let rec print_digits n = if n > 0 then (print_digits (n / 2); print_int (n mod 2))
let _ =
  perms (size - 1);
  print_digits !max; print_newline (); print_digits !sum; print_newline ()

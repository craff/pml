let max = 30000000
let print_digits =
  let rec fn n = if n > 0 then (fn (n / 2); print_int (n mod 2)) in fn
let _ =
  let t = Bytes.make (max + 1) '\001' in
  for p = 2 to 5479 do
    if Bytes.get t p = '\001' then
      begin
        let i = ref (p * p) in
        while !i <= max do Bytes.set t !i '\000'; i := !i + p done
      end
  done;
  let acc = ref 0 in
  for i = max downto 1 do
    if Bytes.get t i = '\001' then acc := (!acc * 31 + i) mod 1099511627776
  done;
  print_digits !acc; print_newline ()

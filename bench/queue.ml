type nat = Z | S of nat
let rec of_int n = if n = 0 then Z else S (of_int (n-1))
let not b = if b then false else true
let xor a b = if a then not b else b
let rec rev_app l1 l2 = match l1 with [] -> l2 | x::l -> rev_app l (x::l2)
let rev l = rev_app l []
let rec pow2 n f x = match n with Z -> f x | S p -> pow2 p f (pow2 p f x)
type elt = { a : bool; b : bool }
type queue = { front : elt list; back : elt list; last : bool }
let push q =
  let l = not q.last in
  { front = q.front; back = { a = l; b = q.last } :: q.back; last = l }
let pop q = match q.front with
  | x::f -> { front = f; back = q.back; last = xor q.last x.a }
  | []   ->
     match rev q.back with
     | x::f -> { front = f; back = []; last = xor q.last x.b }
     | []   -> q
let step q = pop (push q)
let _ =
  let q = pow2 (of_int 12) push { front = []; back = []; last = true } in
  let q = pow2 (of_int 23) step q in
  if q.last then print_string "true\n" else print_string "false\n"

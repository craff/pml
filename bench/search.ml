let rec print_digits n =
  if n <> 0 then
    (print_digits (n lsr 1); print_char (if n land 1 = 0 then '0' else '1'))

let cmp (x : int) (y : int) = if x < y then -1 else if x = y then 0 else 1

(* The same algorithm, for any order. *)
let rec search_from cmp t x lo hi =
  if hi - lo > 1 then
    let m = lo + (hi - lo) / 2 in
    let c = cmp t.(m) x in
    if c = 0 then m else if c > 0 then search_from cmp t x lo m else search_from cmp t x m hi
  else -1

let search cmp t x =
  let lo = 0 and hi = Array.length t - 1 in
  if hi < lo then -1 else
    let c = cmp t.(lo) x in
    if c = 0 then lo else if c > 0 then -1 else
      let c = cmp t.(hi) x in
      if c = 0 then hi else if c < 0 then -1 else search_from cmp t x lo hi

let maximum cmp t =
  let rec fn m i =
    if i < Array.length t - 1 then
      let i = i + 1 in
      if cmp t.(i) t.(m) <= 0 then fn m i else fn i i
    else m
  in fn 0 0

(* The integers of OCaml have 63 bits: we compute with 62 bits in both programs. *)
let mask = (1 lsl 62) - 1
let next x = (x * 1664525 + 1013904223) land 4294967295

let rec searches t n x acc =
  if n = 0 then acc else
    let i = search cmp t (x mod 2000000) in
    let acc = if i < 0 then acc + 1 else acc * 31 + i in
    searches t (n - 1) (next x) (acc land mask)

let rec maximums n x acc =
  if n = 0 then acc else
    let t = Array.init 1000000 (fun i -> (i * x) land 1048575) in
    maximums (n - 1) (next x) ((acc * 31 + maximum cmp t) land mask)

let _ =
  let size = Sys.opaque_identity 1000000 in
  print_digits (searches (Array.init size (fun i -> i)) 3000000 1 0); print_newline ();
  print_digits (maximums 200 1 0); print_newline ()

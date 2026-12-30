(* OCaml has no float32: each result is rounded. *)
let round x = Int32.float_of_bits (Int32.bits_of_float x) [@@inline]
let ( +. ) x y = round (x +. y) [@@inline]
let ( -. ) x y = round (x -. y) [@@inline]
let ( *. ) x y = round (x *. y) [@@inline]
let ( /. ) x y = round (x /. y) [@@inline]
let size = 1000 and limit = 100
let rec escape n a b x y =
  if n = 0 then 0
  else if x *. x +. y *. y <= 4. then
    escape (n-1) a b (x *. x -. y *. y +. a) (2. *. (x *. y) +. b)
  else n
let rec line i j sum =
  if j = 0 then sum else
    let a = 3. *. float j /. float size -. 2. in
    let b = 2. *. float i /. float size -. 1. in
    line i (j-1) (sum + escape limit a b 0. 0.)
let rec lines i sum = if i = 0 then sum else lines (i-1) (line i size sum)
let () = Printf.printf "%d\n" (lines size 0)

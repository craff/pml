type nat = Z | S of nat
let rec of_int n = if n = 0 then Z else S (of_int (n-1))
let not b = if b then false else true
let xor a b = if a then not b else b
type 'a stream = 'a cell Lazy.t
and 'a cell = { hd : 'a; tl : 'a stream }
let get s = let { hd; tl } = Lazy.force s in (hd, tl)
let rec map f s = lazy (let { hd; tl } = Lazy.force s in { hd = f hd; tl = map f tl })
let rec pow2 n f x = match n with Z -> f x | S p -> pow2 p f (pow2 p f x)
let rec alt b = lazy { hd = b; tl = alt (not b) }
type state = { s : bool stream; acc : bool }
let step st = let c = get st.s in { s = snd c; acc = xor st.acc (fst c) }
let _ =
  let st = pow2 (of_int 23) step { s = map not (map not (alt true)); acc = true } in
  if st.acc then print_string "true\n" else print_string "false\n"

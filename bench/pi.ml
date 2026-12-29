(* Unary integers *)
type pos = PZero | PS of pos
type neg = NZero | NP of neg
type int_ = Zero | S of pos | P of neg

let suc = function Zero -> S PZero | S p -> S (PS p)
  | P NZero -> Zero | P (NP s) -> P s
let pre = function Zero -> P NZero | P s -> P (NP s)
  | S PZero -> Zero | S (PS p) -> S p
let of_pos = function PZero -> Zero | PS p -> S p
let of_neg = function NZero -> Zero | NP p -> P p
let rec add n m = match n with
  | Zero -> m | S n -> suc (add (of_pos n) m) | P n -> pre (add (of_neg n) m)
let rec opp_pos = function PZero -> NZero | PS p -> NP (opp_pos p)
let rec opp_neg = function NZero -> PZero | NP p -> PS (opp_neg p)
let opp = function Zero -> Zero | S p -> P (opp_pos p) | P s -> S (opp_neg s)
let sub n m = add n (opp m)
let rec mul n m = match n with
  | Zero -> Zero | S n -> add (mul (of_pos n) m) m | P n -> sub (mul (of_neg n) m) m
let non_negative = function P _ -> false | _ -> true
let positive = function S _ -> true | _ -> false
let le n m = non_negative (sub m n)
let ge n m = le m n
let lt n m = positive (sub m n)
let gt n m = lt m n
let p0 = Zero let p1 = suc p0 let p2 = suc p1 let p3 = suc p2 let p4 = suc p3
let p5 = suc p4 let n1 = pre p0

(* Streams of signed digits *)
type sbit = M | Z | O
type 'a cell = { hd : 'a; tl : 'a stream } and 'a stream = 'a cell Lazy.t
let force = Lazy.force
let cons a s = lazy { hd = a; tl = s }
let rec map f s = lazy (let c = force s in { hd = f c.hd; tl = map f c.tl })
let rec repeat a = lazy { hd = a; tl = repeat a }
let opp_man s = map (function M -> O | Z -> Z | O -> M) s
let bti = function M -> n1 | Z -> p0 | O -> p1

let rec divide_by n x = lazy (
  let { hd = a; tl = x } = force x in
  let { hd = b; tl = x } = force x in
  let d = add (mul p2 a) b in
  if le d (opp n) then
    let k = add d (mul p2 n) in
    { hd = M; tl = divide_by n (lazy { hd = k; tl = x }) }
  else if ge d n then
    let k = sub d (mul p2 n) in
    { hd = O; tl = divide_by n (lazy { hd = k; tl = x }) }
  else { hd = Z; tl = divide_by n (lazy { hd = d; tl = x }) })
let rec average_aux x y = lazy (
  let { hd = x0; tl = x } = force x in
  let { hd = y0; tl = y } = force y in
  { hd = add (bti x0) (bti y0); tl = average_aux x y })
let average x y = divide_by p2 (average_aux x y)
let rec big_average_aux xs = lazy (
  let { hd = x0; tl = xs } = force xs in
  let { hd = x1; tl = xs } = force xs in
  let { hd = a; tl = x0 } = force x0 in
  let { hd = b; tl = x0 } = force x0 in
  let { hd = c; tl = x1 } = force x1 in
  let d = add (add (mul p2 (bti a)) (bti b)) (bti c) in
  { hd = d; tl = big_average_aux (lazy { hd = average x0 x1; tl = xs }) })
let big_average xs = divide_by p4 (big_average_aux xs)

let rec ratio_aux p q r x = lazy (
  let { hd = d; tl = x } = force x in
  let r = add (add r r) (match d with M -> opp p | Z -> p0 | O -> p) in
  if gt r (sub q p) then { hd = O; tl = ratio_aux p q (sub r q) x }
  else if lt r (sub p q) then { hd = M; tl = ratio_aux p q (add r q) x }
  else { hd = Z; tl = ratio_aux p q r x })
let ratio p q x = ratio_aux p q p0 x
let man1 = repeat O let mann1 = repeat M let man0 = repeat Z
let rec arctan_aux p q k x = lazy
  { hd = ratio p1 k x
  ; tl = cons man0 (arctan_aux p q (add k p2) (opp_man (ratio p q x))) }
let rec inv_odds k x = lazy
  { hd = ratio p1 k x; tl = cons man0 (inv_odds (add k p2) (opp_man x)) }
let p7 = add p5 p2

(* The digits are computed in the same order as in pi.pml *)
let rec ahead n x = if n > 0 then ahead (n - 1) (force x).tl
let task n x = lazy (ahead n x; force x)
let rec tasks n s =
  if n = 0 then s else
    let c = force s in
    let x = task (3 * (n - 1) + 3) c.hd in
    let s = tasks (n - 1) c.tl in
    lazy { hd = x; tl = s }
let arctan_half n = big_average (tasks n (cons man1 (cons man0 (inv_odds p3 mann1))))
let arctan_7th n =
  let x = ratio p2 p7 man1 in
  let q = mul p7 p7 in
  big_average (tasks n
    (cons x (cons man0 (arctan_aux p4 q p3 (opp_man (ratio p4 q x))))))
let pi_16th n =
  let y = task n (arctan_7th n) in
  average (arctan_half n) (opp_man (cons Z y))
let rec print n x =
  if n > 0 then begin
    let c = force x in
    print_string (match c.hd with M -> "(-1)" | Z -> "0" | O -> "1");
    print (n - 1) c.tl
  end
let () = print 600 (pi_16th 602); print_newline ()

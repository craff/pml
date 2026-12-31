(** Machine integers and floating point numbers: they are values of the language, and
    their operations are computed by the evaluation and by the equivalence. *)

type kind = { signed : bool; bits : int; float : bool; opaque : opaque option }

(** A type of C which is not known: its values are only given by C, and given to C. They are
    kept in 64 bits. *)
and opaque = { name : string; header : string; c_type : string }

type op = Add | Sub | Mul | Div | Rem | Lt | Leq | Eq
  | And | Or | Xor (** on the bits of integers *)
  | Shl | Shr      (** The shift is read as an unsigned number, and may be larger than the
                       size. The second one keeps the sign. *)
  | To_nat       (** the unary number, only for proofs *)
  | Sqrt | Fma   (** only for floating point numbers: [Fma] is [x*y+z] with one rounding *)
  | Bits         (** from a floating point number to its bits, or from the bits. The bits of
                     [nan] are always the same. *)
  | Cast of kind (** For integers, the lowest bits, or the same number in a larger type. To a
                     floating point number, the nearest one. From a floating point number to
                     an integer, the integral part, or the nearest bound, and 0 for [nan]. *)
  | Array of array_op
  | Extern of extern  (** a function of C: it is only computed by the compiled programs *)

(** Operations on arrays, which have two bounds. The type of the indexes is the kind for
    [Make], [Init] and [New], and it is the one of the array for the others. *)
and array_op =
  | Make         (** from the bounds and an element *)
  | Init         (** from the bounds and a function *)
  | New          (** from an array and the bounds: the elements are not known, and they have
                     the representation of the ones of the array *)
  | Min | Max    (** bounds *)
  | In           (** is an index between them ? *)
  | Get | Set
  | Map          (** first the function *)
  (* A part of an array is the same block at execution, so its bounds are only known by the
     proofs. *)
  | Left | Right (** from a part and an index: the elements before it, and the others *)
  | Set_part
  | Meets        (** is the second part just after the first one ? Only for the proofs *)
  | Join         (** two parts that meet, the first index of each of them, and the last index of
                     the second one *)
  | Whole        (** array, from a part and its bounds *)
  | Modify       (** the same array, but its elements are not known: C is going to change them *)

and extern =
  { header  : string      (** or several ones, with spaces *)
  ; code    : string      (** name of the function, or expression *)
  ; is_call : bool
  ; args    : argument list
  ; names   : string list (** of the arguments, for an expression *)
  ; res     : kind option (** [None] for [void]: the result is then a useless [uint64] *)
  ; nondet  : bool }

and argument =
  | Number of kind
  | Table  of kind * bool (** The elements of an array. May C change them ? *)

(** May this function wait? The other threads then collect the heaps without this one. An array may move
    during this time, so a function with an array never waits. *)
let may_wait e =
  e.nondet && List.length e.args <= 4 && List.for_all (function Number _ -> true | Table _ -> false) e.args

(** An array, or a part of an array. *)
type shape = Array_ | Part

type result =
  | Numb of int64
  | Bool of bool

let u64 = { signed = false; bits = 64; float = false; opaque = None }
let u8 = { u64 with bits = 8 }
let f64 = { u64 with float = true }
let f32 = { f64 with bits = 32 }

let kind_name k = match k.opaque with
  | Some o -> o.name
  | None   ->
  if k.float then Printf.sprintf "float%d" k.bits else
    Printf.sprintf "%sint%d" (if k.signed then "" else "u") k.bits

let kinds =
  let all signed = List.map (fun bits -> { u64 with signed; bits }) [8; 16; 32; 64] in
  List.map (fun k -> (kind_name k, k)) (all false @ all true @ [f32; f64])

let ops =
  [ ("add", Add) ; ("sub", Sub) ; ("mul", Mul) ; ("div", Div) ; ("rem", Rem)
  ; ("lt", Lt) ; ("leq", Leq) ; ("eq", Eq) ]

(** The operations that create an array, and the others, for all the types of indexes. *)
let array_new = [ ("array_make", Array Make) ; ("array_init", Array Init)
                ; ("array_new", Array New) ]
let array_ops =
  [ ("array_min", Array Min) ; ("array_max", Array Max) ; ("array_in", Array In)
  ; ("array_get", Array Get) ; ("array_set", Array Set) ; ("array_map", Array Map)
  ; ("part_set", Array Set_part) ; ("part_left", Array Left) ; ("part_right", Array Right)
  ; ("part_meets", Array Meets) ; ("part_join", Array Join)
  ; ("part_array", Array Whole) ; ("array_modify", Array Modify) ]

let shapes = [ ("array", Array_) ; ("part", Part) ]
let shape_name s = fst (List.find (fun (_,s') -> s = s') shapes)

let bit_ops = [ ("and", And) ; ("or", Or) ; ("xor", Xor) ; ("shl", Shl) ; ("shr", Shr) ]
let float_ops = [ ("sqrt", Sqrt) ; ("fma", Fma) ; ("as_int", Bits) ]

let ops_of k = if k.opaque <> None then [] else
  (if k = u64 then [("to_nat", To_nat)] else [])
  @ List.filter_map (fun (s,k') ->
      if k = k' then None else Some ("to_" ^ s, Cast k')) kinds
  @ (if k.float then float_ops else bit_ops @ array_new)
  @ (if List.mem k [u64; { u64 with bits = 32 }] then [("as_float", Bits)] else [])
  @ List.filter (fun (_,o) -> not (k.float && o = Rem)) ops

let op_name k o = match o with Extern e -> e.code | _ ->
  let is_o (_,o') = o = o' in
  match List.find_opt is_o array_ops with Some (s,_) -> s | None ->
  kind_name k ^ "_" ^ fst (List.find is_o (ops_of k))

(** Operations with the kind in their name, for instance [uint64_add]. It has no meaning
    for the ones of [array_ops]. *)
let find_op : string -> kind * op = fun s ->
  match List.assoc_opt s array_ops with Some o -> (u64, o) | None ->
  let all = List.concat_map (fun (_,k) -> List.map (fun (_,o) -> (k,o)) (ops_of k)) kinds in
  List.find (fun (k,o) -> op_name k o = s) all

let arity = function
  | To_nat | Cast _ | Bits | Sqrt | Array(Min | Max | Modify) -> 1
  | Fma
  | Array(Make | Init | New | Set | Set_part | Whole) -> 3
  | Array Join                                        -> 5
  | _                                                 -> 2

(** Type of the result, if it is a number. *)
let result k o = match o with
  | Cast k' -> k'
  | Bits    -> { k with float = not k.float }
  | Extern { res = Some k'; _ } -> k'
  | _       -> k

(** {5 Floating point numbers}

    They are represented by their bits. The operations are the ones of IEEE 754, rounded to
    the nearest number, and to the even one in the middle. There is only one [nan]: no
    operation gives its bits. *)

let to_float : kind -> int64 -> float = fun k n ->
  if k.bits = 64 then Int64.float_of_bits n else Int32.float_of_bits (Int64.to_int32 n)

(** For [f32], the argument is rounded. *)
let of_float : kind -> float -> int64 = fun k x ->
  if k.bits = 64 then
    if x <> x then 0x7FF8000000000000L else Int64.bits_of_float x
  else if x <> x then 0x7FC00000L
  else Int64.logand (Int64.of_int32 (Int32.bits_of_float x)) 0xFFFFFFFFL

(** A number of 64 bits. The first rounding of large numbers keeps a bit for what is lost, so
    that the second one is correct. *)
let float_of_int : kind -> int64 -> float = fun k n ->
  let odd s n =
    let low = Int64.sub (Int64.shift_left 1L s) 1L in
    let n' = if k.signed then Int64.shift_right n s else Int64.shift_right_logical n s in
    let n' = if Int64.logand n low = 0L then n' else Int64.logor n' 1L in
    ldexp (Int64.to_float n') s
  in
  let small = 0x20000000000000L in
  let low = if k.signed then Int64.neg small else 0L in
  if Int64.compare low n <= 0 && Int64.compare n small < 0 then Int64.to_float n
  else odd 11 n

(** The same to [f64]. *)
let double_of_int : kind -> int64 -> float = fun k n ->
  if k.signed || n >= 0L then Int64.to_float n
  else 2. *. Int64.(to_float (logor (shift_right_logical n 1) (logand n 1L)))

let int_of_float : kind -> float -> int64 = fun k x ->
  let bits = if k.signed then k.bits - 1 else k.bits in
  let bound = ldexp 1. bits in
  let last = if bits = 64 then -1L else Int64.pred (Int64.shift_left 1L bits) in
  if x <> x then 0L
  else if x >= bound then last
  else if k.signed then
    if x <= -. bound then Int64.neg (Int64.shift_left 1L bits) else Int64.of_float x
  else if x <= 0. then 0L
  else if x >= 0x1p63 then Int64.(add min_int (of_float (x -. 0x1p63)))
  else Int64.of_float x

(** In single precision, the product is exact, and the sum is rounded to an odd number before
    the last rounding (Boldo and Melquiond, Emulation of FMA and correctly rounded sums). *)
let fma k x y z =
  if k.bits = 64 then Float.fma x y z else
    let p = x *. y in
    let s = p +. z in
    let b = s -. p in
    let e = (p -. (s -. b)) +. (z -. b) in
    if e = 0. || e <> e || Int64.logand (Int64.bits_of_float s) 1L = 1L then s else
      let up = (e > 0.) = (s > 0.) in
      Int64.float_of_bits ((if up then Int64.succ else Int64.pred) (Int64.bits_of_float s))

let float_eval k o l =
  let numb x = Some (Numb (of_float k x)) in
  match (o, List.map (to_float k) l) with
  | (Add , [x;y])   -> numb (x +. y)
  | (Sub , [x;y])   -> numb (x -. y)
  | (Mul , [x;y])   -> numb (x *. y)
  | (Div , [x;y])   -> numb (x /. y)
  | (Sqrt, [x])     -> numb (sqrt x)
  | (Fma , [x;y;z]) -> numb (fma k x y z)
  | (Lt  , [x;y])   -> Some (Bool (x < y))
  | (Leq , [x;y])   -> Some (Bool (x <= y))
  | (Eq  , [x;y])   -> Some (Bool (x = y))
  | (Bits, [x])     -> numb x
  | (Cast k', [x])  -> Some (Numb (if k'.float then of_float k' x else int_of_float k' x))
  | _               -> None

(** {5 Operations} *)

(** The numbers are kept on 64 bits, extended according to their sign. *)
let wrap k n =
  let s = 64 - k.bits in
  let n = Int64.shift_left n s in
  if k.signed then Int64.shift_right n s else Int64.shift_right_logical n s

let compare_numb k = if k.signed then Int64.compare else Int64.unsigned_compare

(** Number of indexes between two bounds. The indexes are all different, but the size may
    be too large for a real array. *)
let size k lo hi =
  if compare_numb k lo hi > 0 then 0L else Int64.succ (Int64.sub hi lo)

(** The numbers are given modulo 2ⁿ. The division by zero has no result. *)
let eval : kind -> op -> int64 list -> result option = fun k o l ->
  if k.float then float_eval k o l else
  let compare = compare_numb k in
  let (div, rem) = if k.signed then Int64.(div, rem) else Int64.(unsigned_div, unsigned_rem) in
  let numb n = Some (Numb (wrap (result k o) n)) in
  match (o, l) with
  | (Add, [x;y])              -> numb (Int64.add x y)
  | (Sub, [x;y])              -> numb (Int64.sub x y)
  | (Mul, [x;y])              -> numb (Int64.mul x y)
  | (Div, [x;y]) when y <> 0L -> numb (div x y)
  | (Rem, [x;y]) when y <> 0L -> numb (rem x y)
  | (And, [x;y])              -> numb (Int64.logand x y)
  | (Or , [x;y])              -> numb (Int64.logor x y)
  | (Xor, [x;y])              -> numb (Int64.logxor x y)
  | (Shl, [x;y])              ->
     let large = Int64.unsigned_compare y 63L > 0 in
     numb (if large then 0L else Int64.shift_left x (Int64.to_int y))
  | (Shr, [x;y])              ->
     let large = Int64.unsigned_compare y 63L > 0 in
     let y = if large then 63 else Int64.to_int y in
     numb (if k.signed then Int64.shift_right x y
           else if large then 0L else Int64.shift_right_logical x y)
  | (Bits, [x])               ->
     let k = result k o in Some (Numb (of_float k (to_float k x)))
  | (Cast k', [x]) when k'.float ->
     let x = if k'.bits = 64 then double_of_int k x else float_of_int k x in
     Some (Numb (of_float k' x))
  | (Cast _, [x])             -> numb x
  | (Lt , [x;y])              -> Some (Bool (compare x y < 0))
  | (Leq, [x;y])              -> Some (Bool (compare x y <= 0))
  | (Eq , [x;y])              -> Some (Bool (x = y))
  | _                         -> None

(** The shortest decimal number which is read as this one. *)
let float_string : kind -> int64 -> string = fun k n ->
  let x = to_float k n in
  let rec fn d =
    let s = Printf.sprintf "%.*g" d x in
    if d >= 17 || of_float k (float_of_string s) = n then s else fn (d+1)
  in
  fn 1

let print_numb ch k n =
  if k.float then Format.fprintf ch "%sf%d" (float_string k n) k.bits
  else if k.signed then Format.fprintf ch "%Ldi%d" n k.bits
  else Format.fprintf ch "%Luu%d" n k.bits

(** The decimal number, or the hexadecimal one, is first rounded to [f64]. We refuse the ones
    where the second rounding may be wrong. *)
let float_numb k s =
  let x = float_of_string s in
  let round x = to_float k (of_float k x) in
  (* [x] is as far from another number as from the one that is chosen *)
  let d = x -. round x in
  if d <> 0. && round (x +. d) = x +. d then failwith "in the middle of two numbers";
  if abs_float (round x) = infinity then failwith "number too big";
  (k, of_float k x)

(** Read a constant, for instance [255u8], [-1i64], [1.5e3f32] or [0x1.8p-3f64]. *)
let numb : string -> kind * int64 = fun s ->
  let i = max 0 (String.length s - 3) in
  match List.assoc_opt (String.sub s i (String.length s - i)) [("f32", f32); ("f64", f64)] with
  | Some k -> float_numb k (String.sub s 0 i)
  | None   ->
  let i = try String.index s 'u' with Not_found -> String.index s 'i' in
  let bits = int_of_string (String.sub s (i+1) (String.length s - i - 1)) in
  let k = { u64 with signed = s.[i] = 'i'; bits } in
  let s = String.sub s 0 i in
  let n = Int64.of_string (if k.signed then s else "0u" ^ s) in
  if wrap k n <> n then failwith "number too big"; (k, n)

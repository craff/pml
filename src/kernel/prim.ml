(** Machine integers: they are values of the language, and their operations are computed
    by the evaluation and by the equivalence. *)

type kind = { signed : bool; bits : int }

type op = Add | Sub | Mul | Div | Rem | Lt | Leq | Eq
  | To_nat       (** the unary number, only for proofs *)
  | Cast of kind (** the lowest bits, or the same number in a larger type *)
  | Array of array_op

(** Operations on arrays, which have two bounds. The type of the indexes is the kind for
    [Make], [Init], [New], [Left], [Right] and [Join], and it is the one of the array for the
    others. *)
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
  | Get_part | Set_part
  | Join         (** two parts next to each other, the first index of each of them, and the
                     last index of the second one *)
  | Whole        (** array, from a part and its bounds *)

(** An array, or a part of an array. *)
type shape = Array_ | Part

type result =
  | Numb of int64
  | Bool of bool

let u64 = { signed = false; bits = 64 }
let u8 = { signed = false; bits = 8 }

let kind_name k = Printf.sprintf "%sint%d" (if k.signed then "" else "u") k.bits

let kinds =
  let all signed = List.map (fun bits -> { signed; bits }) [8; 16; 32; 64] in
  List.map (fun k -> (kind_name k, k)) (all false @ all true)

let ops =
  [ ("add", Add) ; ("sub", Sub) ; ("mul", Mul) ; ("div", Div) ; ("rem", Rem)
  ; ("lt", Lt) ; ("leq", Leq) ; ("eq", Eq) ]

(** The operations that create an array, and the others, for all the types of indexes. *)
let array_new = [ ("array_make", Array Make) ; ("array_init", Array Init)
                ; ("array_new", Array New) ; ("part_left", Array Left)
                ; ("part_right", Array Right) ; ("part_join", Array Join) ]
let array_ops =
  [ ("array_min", Array Min) ; ("array_max", Array Max) ; ("array_in", Array In)
  ; ("array_get", Array Get) ; ("array_set", Array Set) ; ("array_map", Array Map)
  ; ("part_get", Array Get_part) ; ("part_set", Array Set_part)
  ; ("part_array", Array Whole) ]

let shapes = [ ("array", Array_) ; ("part", Part) ]
let shape_name s = fst (List.find (fun (_,s') -> s = s') shapes)

let ops_of k =
  (if k = u64 then [("to_nat", To_nat)] else [])
  @ List.filter_map (fun (s,k') ->
      if k = k' then None else Some ("to_" ^ s, Cast k')) kinds
  @ array_new
  @ ops

let op_name k o =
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
  | To_nat | Cast _ | Array(Min | Max) -> 1
  | Array(Make | Init | New | Set | Set_part | Whole) -> 3
  | Array Join                                        -> 5
  | _                                                 -> 2

(** Type of the result, if it is a machine integer. *)
let result k o = match o with Cast k' -> k' | _ -> k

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
  let compare = compare_numb k in
  let (div, rem) = if k.signed then Int64.(div, rem) else Int64.(unsigned_div, unsigned_rem) in
  let numb n = Some (Numb (wrap (result k o) n)) in
  match (o, l) with
  | (Add, [x;y])              -> numb (Int64.add x y)
  | (Sub, [x;y])              -> numb (Int64.sub x y)
  | (Mul, [x;y])              -> numb (Int64.mul x y)
  | (Div, [x;y]) when y <> 0L -> numb (div x y)
  | (Rem, [x;y]) when y <> 0L -> numb (rem x y)
  | (Cast _, [x])             -> numb x
  | (Lt , [x;y])              -> Some (Bool (compare x y < 0))
  | (Leq, [x;y])              -> Some (Bool (compare x y <= 0))
  | (Eq , [x;y])              -> Some (Bool (x = y))
  | _                         -> None

let print_numb ch k n =
  if k.signed then Format.fprintf ch "%Ldi%d" n k.bits
  else Format.fprintf ch "%Luu%d" n k.bits

(** Read a constant, for instance [255u8] or [-1i64]. *)
let numb : string -> kind * int64 = fun s ->
  let i = try String.index s 'u' with Not_found -> String.index s 'i' in
  let bits = int_of_string (String.sub s (i+1) (String.length s - i - 1)) in
  let k = { signed = s.[i] = 'i'; bits } in
  let s = String.sub s 0 i in
  let n = Int64.of_string (if k.signed then s else "0u" ^ s) in
  if wrap k n <> n then failwith "number too big"; (k, n)

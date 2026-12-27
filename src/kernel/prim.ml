(** Machine integers: they are values of the language, and their operations are computed
    by the evaluation and by the equivalence. *)

type kind = U64

type op = Add | Sub | Mul | Div | Rem | Lt | Leq | Eq
  | To_nat (** the unary number, only for proofs *)

type result =
  | Numb of int64
  | Bool of bool

let kinds = [("uint64", U64)]

let ops =
  [ ("add", Add) ; ("sub", Sub) ; ("mul", Mul) ; ("div", Div) ; ("rem", Rem)
  ; ("lt", Lt) ; ("leq", Leq) ; ("eq", Eq) ; ("to_nat", To_nat) ]

let name l x = fst (List.find (fun (_,y) -> x = y) l)
let kind_name = name kinds
let op_name k o = kind_name k ^ "_" ^ name ops o

(** Operations with the kind in their name, for instance [uint64_add]. *)
let find_op : string -> kind * op = fun s ->
  let all = List.concat_map (fun (_,k) -> List.map (fun (_,o) -> (k,o)) ops) kinds in
  List.find (fun (k,o) -> op_name k o = s) all

let arity = function To_nat -> 1 | _ -> 2

(** The numbers are given modulo 2⁶⁴. The division by zero has no result. *)
let eval : kind -> op -> int64 list -> result option = fun U64 o l ->
  let lt x y = Int64.unsigned_compare x y < 0 in
  match (o, l) with
  | (Add, [x;y]) -> Some (Numb (Int64.add x y))
  | (Sub, [x;y]) -> Some (Numb (Int64.sub x y))
  | (Mul, [x;y]) -> Some (Numb (Int64.mul x y))
  | (Div, [x;y]) when y <> 0L -> Some (Numb (Int64.unsigned_div x y))
  | (Rem, [x;y]) when y <> 0L -> Some (Numb (Int64.unsigned_rem x y))
  | (Lt , [x;y]) -> Some (Bool (lt x y))
  | (Leq, [x;y]) -> Some (Bool (not (lt y x)))
  | (Eq , [x;y]) -> Some (Bool (x = y))
  | _            -> None

let print_numb ch U64 n = Format.fprintf ch "%Luu64" n

(** Read a number written in base 10. *)
let numb : kind -> string -> int64 = fun U64 s ->
  try Int64.of_string ("0u" ^ s) with Failure _ -> failwith "number too big"

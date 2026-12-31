(** The value of [extern "header.h" val f : type = name]: a function whose body is the call to C.
    The arguments are the ones of the type, without the proofs. *)

open Extra
open Pos
open Sorts
open Ast

exception No_c_type of prop * string

(** The last bits are not the same for all the libraries, nor for the constants of clang. *)
exception Float_result of prop

type argument = Number of Prim.kind | Proof

let rec strip a = match (Norm.whnf a).elt with
  | HDef(_,d)             -> strip d.expr_def
  | Rest(a,_) | Memb(_,a) -> strip a
  | Exis(V,f)             -> strip (bndr_term f)
  | e                     -> e

let is_unit a = match a with
  | Prod(m,_) -> A.is_empty m
  | _         -> false

let argument a = match strip a with
  | Mach k                         -> Number k
  | a' when is_unit a'             -> Proof
  | _                              -> raise (No_c_type(a, "this argument"))

(** Kinds of the arguments and of the result, and is it deterministic ? *)
let rec signature a = match (Norm.whnf a).elt with
  | HDef(_,d)          -> signature d.expr_def
  | Univ(_,f)          -> signature (bndr_term f)
  | Impl(_,a)          -> signature a
  | Func(e,a,b,NoLz,_) ->
     let (args, res, nondet) = signature b in
     (argument a :: args, res, nondet || Effect.(know_present NonDet e))
  | _                  ->
     match strip a with
     | Mach k                      -> ([], Some k, false)
     | a' when is_unit a'          -> ([], None, false)
     | _                           -> raise (No_c_type(a, "the result"))

let term : pos -> string -> string -> bool -> prop -> term = fun pos header code is_call a ->
  let (args, res, nondet) = signature a in
  let is_float = match res with Some k -> k.Prim.float | None -> false in
  if is_float && not nondet then raise (Float_result a);
  let kinds = List.filter_map (function Number k -> Some k | Proof -> None) args in
  let ext = { Prim.header; code; is_call; args = kinds; res; nondet } in
  let unit = reco pos A.empty in
  let call vs =
    let t = oper pos (Option.default Prim.u64 res) (Prim.Extern ext) (List.rev vs) in
    let t = if res <> None then t else
      appl pos NoLz (valu pos (labs pos NoLz None (none "_") (fun _ -> valu pos unit))) t in
    hint pos (none Axiom) t
  in
  let rec build i vs = function
    | []      -> call vs
    | a::args ->
       (* a function is identified by the position of its variable *)
       let p = { pos with offset_start = pos.offset_start + i } in
       valu pos (labs pos NoLz None (in_pos p (Printf.sprintf "x%d" i)) (fun x ->
         build (i+1) (if a = Proof then vs else vari p x :: vs) args))
  in
  Bindlib.unbox (build 0 [] args)

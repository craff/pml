(** The value of [extern "header.h" val f : type = name]: a function whose body is the call to C.
    The arguments are the ones of the type, without the proofs.

    For C, a function may change an array. For PML, it gives a new one, in a record of the result where
    the field has the name of the argument: [∀t∈array⟨i,a⟩, … ⇒ꜝ { t : array⟨i,a⟩ ; result : int64 }]. *)

open Extra
open Pos
open Ast

exception No_c_type of prop * string

(** The last bits are not the same for all the libraries, nor for the constants of clang. *)
exception Float_result of prop

(** Without the names of the types. *)
let rec unfold : type a. a ex loc -> a ex loc = fun a ->
  let rec head : type a. a ex loc -> a ex loc option = fun a -> match a.elt with
    | HDef(_,d)   -> Some d.expr_def
    | HApp(s,f,b) -> Option.map (fun f -> none (HApp(s,f,b))) (head f)
    | _           -> None
  in
  let a = Norm.whnf a in
  match head a with Some a -> unfold a | None -> a

let rec strip a = match (unfold a).elt with
  | Rest(a,_) | Memb(_,a) -> strip a
  | Exis(_,f)             -> strip (bndr_term f)
  | e                     -> e

type argument = Kept of string * Prim.kind * bool (** Is it an array ? *) | Proof

let argument name a = match strip a with
  | Mach k                      -> Kept(name, k, false)
  | Prod(m,_) when A.is_empty m -> Proof
  | Arra(Prim.Array_,_,b)       ->
     (match strip b with
      | Mach k -> Kept(name, k, true)
      | _      -> raise (No_c_type(a, "the elements of an array in")))
  | _                           -> raise (No_c_type(a, "an argument of"))

(** Name of the variable which is equal to this argument. *)
let name_of_arg a = match (unfold a).elt with
  | Memb({elt = Valu {elt = Vari(_,x); _}; _}, _) -> Bindlib.name_of x
  | _                                             -> ""

(** Arguments, fields of the result, or the result itself, and is it deterministic ? *)
let rec signature a = match (unfold a).elt with
  | Univ(_,f)          -> signature (snd (bndr_open f))
  | Impl(_,a)          -> signature a
  | Func(e,a,b,NoLz,_) ->
     let (args, fields, res, nondet) = signature b in
     (argument (name_of_arg a) a :: args, fields, res, nondet || Effect.(know_present NonDet e))
  | _                  ->
     let field l (_,b) fs = match strip b with
       | Mach k when l = "result" -> (l, Some k) :: fs
       | Arra _                   -> (l, None) :: fs
       | _                        -> raise (No_c_type(b, "the result of"))
     in
     match strip a with
     | Mach k    -> ([], [], Some k, false)
     | Prod(m,_) ->
        let fs = A.fold field m [] in
        ([], List.filter_map (fun (l,k) -> if k = None then Some l else None) fs
         , List.fold_left (fun r (_,k) -> if k <> None then k else r) None fs, false)
     | _         -> raise (No_c_type(a, "the result of"))

let term : pos -> string -> string -> bool -> prop -> term = fun pos header code is_call a ->
  let (args, fields, res, nondet) = signature a in
  let is_float = match res with Some k -> k.Prim.float | None -> false in
  if is_float && not nondet then raise (Float_result a);
  let is_arg l = List.exists (function Kept(x,_,true) -> x = l | _ -> false) args in
  if not (List.for_all is_arg fields) then raise (No_c_type(a, "a new array in the result of"));
  let kept = function
    | Proof           -> None
    | Kept(x,k,false) -> Some (x, Prim.Number k)
    | Kept(x,k,true)  -> Some (x, Prim.Table(k, List.mem x fields)) in
  let (names, args') = List.split (List.filter_map kept args) in
  let names = if is_call then [] else names in
  let ext = { Prim.header; code; is_call; args = args'; names; res; nondet } in
  (* the flow of the values identifies the nodes by their positions *)
  let count = ref 0 in
  let here () = incr count; { pos with offset_start = pos.offset_start + !count } in
  let let_ name t u =
    let p = here () in
    appl p NoLz (valu p (labs p NoLz None (in_pos p name) u)) t in
  let reco l = valu pos (reco (here ()) (List.fold_left (fun m (l,v) -> A.add l (no_pos, v) m) A.empty l)) in
  let kind = Option.default Prim.u64 res in
  let call vs arrays =
    let_ "r" (oper pos kind (Prim.Extern ext) vs) (fun r ->
      let r = vari no_pos r in
      match (fields, res) with
      | ([], Some _)  -> valu pos r
      | (_ , None)    -> reco arrays
      | (_ , Some _)  -> reco (("result", r) :: arrays))
  in
  (* the arrays that C changes are first updated: the program is refused if the old ones are read after *)
  let rec modify vs arrays l = match l with
    | []                                         -> call (List.rev vs) arrays
    | (Kept(x,_,true), v)::l when List.mem x fields ->
       let_ x (let_ Flow.update (valu pos v) (fun old ->
                oper pos Prim.u64 (Prim.Array Prim.Modify) [vari no_pos old])) (fun t ->
         let t = vari no_pos t in modify (t :: vs) ((x,t) :: arrays) l)
    | (Proof, _)::l                              -> modify vs arrays l
    | (Kept _, v)::l                             -> modify (v :: vs) arrays l
  in
  let rec build vs = function
    | []      -> hint pos (none (Trust (not nondet))) (modify [] [] (List.rev vs))
    | a::args ->
       let p = here () in
       let name = match a with Kept(x,_,_) when x <> "" -> x | _ -> "x" in
       valu pos (labs pos NoLz None (in_pos p name) (fun x -> build ((a, vari p x) :: vs) args))
  in
  Bindlib.unbox (build [] args)

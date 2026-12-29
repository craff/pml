(** Tail calls modulo constructors. In [x::f y], the block is allocated before the call,
    and [f] writes its result in it. So the call is a tail call, and the function is a loop.

    A function [f] gets another version for each position of a field that it fills: it has
    this block as first argument, and its result is not used. Nothing else knows the block
    before the end.

    This is an old idea (Risch 1973, Friedman and Wise 1975). See F. Bour, B. Clément and
    G. Scherer, "Tail modulo cons" (JFLA 2021) for OCaml, and D. Leijen and A. Lorenzen, "Tail
    recursion modulo context" (POPL 2023) for a proof, and the problem of the continuations
    that are used several times. *)

open Extra
open Ir
open Code

(** The code after a call whose result is [r], if it only builds a block with [r] in a
    single field: instructions to execute before the call, result, and block and position
    of the field. *)
let split : string -> code -> (instr list * op * (string * int)) option = fun r c ->
  let rec fn names acc cell c =
    let is_r o = List.mem o names in
    let used i = List.exists (function Loc x -> uses x (Seq(i, Abort "")) | _ -> false) names in
    match (c, cell) with
    | (Seq(Move(x,o),c), _) when is_r o -> fn (Loc x :: names) acc cell c
    | (Seq(Alloc(x,size,(Values _ as k),fs),c), None) when List.exists (fun (_,o) -> is_r o) fs ->
       (match List.filter (fun (_,o) -> is_r o) fs with
        | [(i,_)] ->
           let fs = List.map (fun (j,o) -> (j, if i = j then Cst CUnit else o)) fs in
           fn names (Alloc(x,size,k,fs) :: acc) (Some (x,i)) c
        | _       -> None)
    | (Seq((Move _ | Load _ | Dyn _ | Arg _ | Unbox _ | Dyn_raw _ | Arg_raw _ | Load_mixed _
           | Load_packed _ | Load_small _ | Open _ | Prim _ | Box _ | Alloc(_,_,Values _,_)
           | Fill _ | Fill_mixed _ | Fill_small _ | Pack _) as i, c), _) when not (used i) ->
       fn names (i::acc) cell c
    | (Ret [o], Some cell) when not (is_r o) -> Some (List.rev acc, o, cell)
    | _                                      -> None
  in
  fn [Loc r] [] None c

(** All the calls of a function. *)
let calls : low_fun -> call list = fun f ->
  let rec fn acc c = match c with
    | Tail c          -> c :: acc
    | Seq(Call(_,c0),c) -> fn (c0 :: acc) c
    | Seq(_,c)        -> fn acc c
    | Join(_,c,d)     -> fn (fn acc c) d
    | _               -> List.fold_left fn acc (branches c)
  in
  fn [] f.code

(** The functions that a function calls directly, and the ones that they call, etc. *)
let reachable : low_fun list -> string -> (string, unit) Hashtbl.t = fun funs ->
  let tbl = Hashtbl.create 101 in
  let add f =
    let direct (c : call) = match c.fn with Direct g -> Some g | _ -> None in
    Hashtbl.replace tbl f.name (List.filter_map direct (calls f)) in
  List.iter add funs;
  let direct f = try Hashtbl.find tbl f with Not_found -> [] in
  let reach = Hashtbl.create 101 in
  fun f ->
    try Hashtbl.find reach f with Not_found ->
      let seen = Hashtbl.create 11 in
      let rec visit g =
        if not (Hashtbl.mem seen g) then (Hashtbl.add seen g (); List.iter visit (direct g)) in
      List.iter visit (direct f); Hashtbl.add reach f seen; seen

(** Why is this call of the function [f] not transformed? *)
let reason : low_fun list -> string -> call -> string = fun funs f c -> match c.fn with
  | Runtime _ -> "it is not a call of a function"
  | Closure _ -> "the function is not known"
  | Direct g  ->
     match List.find_opt (fun h -> h.name = g) funs with
     | None                         -> "the function is not known"
     | Some h when h.callcc         ->
        "the type of the function allows continuations, use ⇒ or ⇏"
     | Some h when h.res <> Repr.Word -> "the result is a machine integer"
     | Some _ when not (Hashtbl.mem (reachable funs g) f) -> "it is not a recursive call"
     | Some _                       ->
        "the result must be returned, or be in a single field of a constructor that is returned"

let transform : low_fun list -> low_fun list = fun funs ->
  let tbl = Hashtbl.create 101 in
  List.iter (fun f -> Hashtbl.replace tbl f.name f) funs;
  let reachable = reachable funs in
  (* A continuation may be used several times, and each time would fill the same block. *)
  let ok f g = match Hashtbl.find_opt tbl g with
    | Some g      -> g.res = Repr.Word && not g.callcc
                     && Hashtbl.mem (reachable g.name) f && Hashtbl.mem (reachable f) g.name
    | None        -> false
  in
  let versions = Hashtbl.create 11 in
  let news = ref [] in
  (* the versions that may be called with a block which is not new *)
  let old = Hashtbl.create 11 in
  let temp s = Printf.sprintf "%s.%d" s (new_id ()) in
  let rec version g i =
    try Hashtbl.find versions (g,i) with Not_found ->
      let f = Hashtbl.find tbl g in
      let name = Printf.sprintf "%s_dst%d" g i in
      Hashtbl.add versions (g,i) name;
      let dst = temp "dst" in
      let code = code f (Some (dst, i)) f.code in
      news := { f with name; params = dst :: f.params; code; closed = None; fresh = Some dst; origin = Some g } :: !news;
      name
  and call g cell i (c : call) =
    let g = version g i in
    { c with fn = Direct g; args = Loc cell :: c.args; from = Flow.Non; alloc = `Fun g }
  and code f dst c = match (c, dst) with
    | (Seq(Call([r], ({ fn = Direct g; _ } as cl)) as i, c), _) when ok f.name g ->
       (match (split r c, dst) with
        | (None, _)                          -> Seq(i, code f dst c)
        | (Some (is, o, (x,i)), None)        ->
           add is (Seq(Call([temp "r"], call g x i cl), Ret [o]))
        | (Some (is, o, (x,i)), Some (d,j))  ->
           let is_new = List.exists (function Alloc(y,_,_,_) -> o = Loc y | _ -> false) is in
           add is (Seq(Plug(d,j,o,is_new), Tail (call g x i cl))))
    | (Tail ({ fn = Direct g; _ } as cl), Some (d,i)) when ok f.name g ->
       let c = call g d i cl in Hashtbl.replace old (g,i) (); Tail c
    | (Tail cl, Some (d,i))  ->
       let r = temp "r" in
       Seq(Call([r], cl), Seq(Plug(d,i,Loc r,false), Ret [Cst CUnit]))
    | (Ret [o], Some (d,i))  -> Seq(Plug(d,i,o,false), Ret [Cst CUnit])
    | (Seq(i,c), _)          -> Seq(i, code f dst c)
    | (Join(xs,c,d), _)      -> Join(xs, code f dst c, code f dst d)
    | ((If _ | Switch _), _) -> map_branches (code f dst) c
    | _                      -> c
  and add is c = List.fold_right (fun i c -> Seq(i,c)) is c in
  let fn f =
    if f.res = Repr.Word && f.lazy_ = NoLz then { f with code = code f None f.code } else f in
  let funs = List.map fn funs in
  let is_old = Hashtbl.fold (fun k () l -> Hashtbl.find versions k :: l) old [] in
  let fn f = if List.mem f.name is_old then { f with fresh = None } else f in
  funs @ List.rev_map fn !news

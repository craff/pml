(** Results in registers. When a function always returns a new block, or an atom, and the
    program only reads the fields of the result, the block is not needed: another version of
    the function returns its header and its words. This is for the pairs, the records, and
    the constructors with arguments. *)

open Extra
open Ir
open Code

(** Constant header of an atom: it is even, the ones of the blocks are odd. *)
let atom n = Cst (CNum(Prim.u64, Int64.of_int (2 * n)))

(** Is the block [x] only filled, and returned ? *)
let rec only_returned x c = match c with
  | Ret _                                                         -> true
  | Seq((Fill(y,_,o) | Fill_small(y,_,_,o)), c) when y = x        -> o <> Loc x && only_returned x c
  | Seq(i,c)    -> not (uses x (Seq(i, Abort ""))) && only_returned x c
  | Join(_,c,d) -> not (uses x c) && only_returned x d
  | If _ | Switch _ ->
     not (List.mem (Loc x) (tested c)) && List.for_all (only_returned x) (branches c)
  | c           -> not (uses x c)

(** Are only the fields and the constructor of [x] used ? *)
let rec only_read x c =
  let is o = o = Loc x in
  match c with
  | Seq(Move(y,o),c) when is o                                          -> only_read x c && only_read y c
  | Seq((Load(_,o,_) | Unbox(_,o,_) | Load_small(_,o,_,_,_)),c) when is o -> only_read x c
  | Seq(i,c)      -> not (uses x (Seq(i, Abort ""))) && only_read x c
  | Join(_,c,d)   -> only_read x c && only_read x d
  | If(l,d)       ->
     let test (t,c) = only_read x c && match t with
       | Atomic _ | Block _ | Has_tag _ -> true
       | t                              -> not (is (test_op t))
     in
     List.for_all test l && only_read x d
  | Switch(_,_,l) -> List.for_all (fun (_,c) -> only_read x c) l
  | c             -> not (uses x c)

type block = { size : int * int; index : int; fields : (int * op) list; fills : instr list }

(** The results of a function: blocks, atoms, and functions which give it at the end. *)
type result = Block of block | Atom of int | Call_of of string | Unknown

module M = Map.Make(String)

(** Replace the results of the code by [fn], which receives a description of each one. The
    blocks which are only for the result are removed. *)
let map_results : (result -> code -> code) -> code -> code = fun fn c ->
  let rec code env c = match c with
    | Seq(Alloc(x,size,Values index,fields),c) when only_returned x c ->
       code (M.add x { size; index; fields; fills = [] } env) c
    | Seq((Fill(x,_,_) | Fill_small(x,_,_,_)) as i, c) when M.mem x env ->
       let b = M.find x env in code (M.add x { b with fills = i :: b.fills } env) c
    | Seq(i,c)                                 -> Seq(i, code env c)
    | Join(xs,c,d)                             -> Join(xs, c, code env d)
    | If _ | Switch _                          -> map_branches (code env) c
    | Ret [Loc x] when M.mem x env             -> fn (Block (M.find x env)) c
    | Ret [Cst (CAtom n)]                      -> fn (Atom n) c
    | Ret [Cst CUnit]                          -> fn (Atom 0) c
    | Tail { fn = Direct g; res = Repr.Word; _ } -> fn (Call_of g) c
    | Ret _ | Tail _                           -> fn Unknown c
    | Yield _ | Abort _ | Throw _              -> c
  in
  code M.empty c

(** The pieces of two blocks. *)
let join p q =
  { values = max p.values q.values
  ; words = List.sort_uniq compare (p.words @ q.words) }

let pieces_of b =
  let words = List.filter_map (function Fill(_,i,_) -> Some i | _ -> None) b.fills in
  { values = fst b.size; words }

(** Too many registers would be in memory. *)
let is_small p = List.length (List.filter (fun k -> k <> Address) (registers p)) <= 4

(** The functions that can return pieces, with these pieces. *)
let candidates : low_fun list -> (string, pieces) Hashtbl.t = fun funs ->
  let tbl = Hashtbl.create 101 in
  let results = Hashtbl.create 101 in
  let init f =
    if f.res = Repr.Word && f.lazy_ = NoLz && f.fresh = None then
      begin
        let l = ref [] in
        ignore (map_results (fun r c -> l := r :: !l; c) f.code);
        if not (List.mem Unknown !l) then
          begin
            Hashtbl.add results f.name !l;
            let add p r = match r with Block b -> join p (pieces_of b) | _ -> p in
            Hashtbl.add tbl f.name (List.fold_left add { values = 0; words = [] } !l)
          end
      end
  in
  List.iter init funs;
  let changed = ref true in
  let remove f = Hashtbl.remove tbl f; changed := true in
  let set f p = if Hashtbl.find tbl f <> p then (Hashtbl.replace tbl f p; changed := true) in
  let fn f l =
    let call r = match r with
      | Call_of g when Hashtbl.mem tbl f ->
         (match Hashtbl.find_opt tbl g with
          | None   -> remove f
          | Some q -> let p = join (Hashtbl.find tbl f) q in set f p; set g p)
      | _         -> ()
    in
    List.iter call l;
    match Hashtbl.find_opt tbl f with
    | Some p when not (is_small p) -> remove f
    | _                            -> ()
  in
  while !changed do changed := false; Hashtbl.iter fn results done;
  (* without any block, there is nothing to gain *)
  Hashtbl.filter_map_inplace (fun _ p ->
    if p.values = 0 && p.words = [] then None else Some p) tbl;
  tbl

let transform : low_fun list -> low_fun list = fun funs ->
  let pieces = candidates funs in
  let source = Hashtbl.create 101 in
  List.iter (fun f -> Hashtbl.replace source f.name f) funs;
  let versions = Hashtbl.create 11 in
  let news = ref [] in
  let temp s = Printf.sprintf "%s.%d" s (new_id ()) in
  let rec version g =
    if not (Hashtbl.mem versions g) then
      begin
        Hashtbl.add versions g ();
        let f = Hashtbl.find source g and p = Hashtbl.find pieces g in
        let code = map_results (result p) (code f.code) in
        news := { f with name = g ^ "_pieces"; pieces = Some p; code; closed = None
                       ; origin = Some (Option.default g f.origin) } :: !news
      end;
    g ^ "_pieces"
  and call g (c : call) =
    let p = Hashtbl.find pieces g in
    let g = version g in { c with fn = Direct g; pieces = Some p; alloc = `Fun g }
  and result p r c = match (r, c) with
    | (Block b, _)        ->
       let h = temp "h" in
       let value i = try List.assoc i b.fields with Not_found -> Cst CUnit in
       let word i =
         let fn i' = match i' with Fill(_,j,o) when i = j -> Some o | _ -> None in
         match List.filter_map fn b.fills with o::_ -> o | [] -> Cst CUnit in
       let small i = match i with Fill_small(_,i,s,o) -> Some (i,s,o) | _ -> None in
       Seq(Header(h, b.size, b.index, List.filter_map small b.fills),
           Ret (List.init p.values value @ Loc h :: List.map word p.words))
    | (Atom n, _)         ->
       Ret (List.init p.values (fun _ -> Cst CUnit) @ atom n :: List.map (fun _ -> Cst CUnit) p.words)
    | (Call_of g, Tail c) -> Tail (call g c)
    | _                   -> assert false
  and code c = match c with
    | Seq(Call([x], ({ fn = Direct g; res = Repr.Word; _ } as cl)), c)
         when Hashtbl.mem pieces g && only_read x c ->
       let cl = call g cl in
       let names = List.map (fun _ -> temp x) (registers (Hashtbl.find pieces g)) in
       Seq(Call(names, cl), Seq(Group(x, Hashtbl.find pieces g, names), code c))
    | Seq(i,c)        -> Seq(i, code c)
    | Join(xs,c,d)    -> Join(xs, code c, code d)
    | If _ | Switch _ -> map_branches code c
    | Ret _ | Tail _ | Yield _ | Abort _ | Throw _ -> c
  in
  let funs = List.map (fun f -> { f with code = code f.code }) funs in
  funs @ List.rev !news

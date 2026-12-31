(** Evaluation of the intermediate language, where the records are written in the blocks
    of older ones as {!module:Temporal} says. It checks that a field is never read after
    it has been overwritten. *)

open Ast
open Ir
module I = Map.Make(Int)

type value =
  | VUnit
  | VNum of int64
  | VTab of table
  | VCon of string * value
  | VRec of record
  | VFun of lam * env ref
  | VLaz of lam * env ref * value option ref
  | VSav of (value -> value)
  | VRef of value ref           (** recursive value *)

and record =
  { node   : Flow.t
  ; values : (int * value) list
  ; seen   : (int * int) list   (** versions of the fields when it was built *)
  ; block  : block }

(** Number of times that each field was written, and the last record. *)
and block =
  { versions     : (int, int) Hashtbl.t
  ; mutable last : record option }

(** An array, or a part of it, with the number of updates of each element of the block, when
    it was created and now. *)
and table =
  { lo      : int64
  ; cells   : value array
  ; start   : int        (** position of the first element in the block *)
  ; age     : int array
  ; total   : int array }

and env = value I.t

type stats = { mutable built : int; mutable reused : int; mutable errors : int }

exception Stop of string
exception C_function of string

let run : info -> (valu -> Temporal.reuse option) -> stats = fun info reuse ->
  let stats = { built = 0; reused = 0; errors = 0 } in
  let globals = Hashtbl.create 101 in
  let clock = ref (VCon("Zero", VUnit)) in
  let rec deref v = match v with VRef r -> deref !r | _ -> v in
  let version b i = try Hashtbl.find b.versions i with Not_found -> 0 in
  let build env v node values =
    stats.built <- stats.built + 1;
    let old = match reuse v with
      | None   -> None
      | Some r ->
         match deref (I.find r.old.id env) with
         | VRec o -> Some (o, r.changes)
         | _      -> None
    in
    let block = match old with
      | None       -> { versions = Hashtbl.create 3; last = None }
      | Some (o,l) ->
         stats.reused <- stats.reused + 1;
         (match o.block.last with
          | Some r when r == o -> ()
          | _                  -> stats.errors <- stats.errors + 1);
         List.iter (fun i -> Hashtbl.replace o.block.versions i (version o.block i + 1)) l;
         o.block
    in
    let seen = List.map (fun (i,_) -> (i, version block i)) values in
    let r = { node; values; seen; block } in
    block.last <- Some r; VRec r
  in
  let table lo cells =
    let age = Array.map (fun _ -> 0) cells in
    VTab { lo; cells; start = 0; age; total = Array.copy age } in
  let cell t i =
    if t.age.(i) <> t.total.(t.start + i) then stats.errors <- stats.errors + 1;
    t.cells.(i) in
  let cells t = Array.mapi (fun i _ -> cell t i) t.cells in
  let rec glob g =
    try Hashtbl.find globals g.gname with Not_found ->
      let v = term I.empty g.gterm (fun v -> v) in
      Hashtbl.add globals g.gname v; v

  and valu env v = match v with
    | Var x           -> I.find x.id env
    | Glob g          -> glob g
    | Unit            -> VUnit
    | Num(_,n)        -> VNum n
    | Tab(_,_,n,l)    -> table n (Array.of_list (List.map (valu env) l))
    | Lam l           ->
       if l.laz = NoLz then VFun(l, ref env) else VLaz(l, ref env, ref None)
    | Con(k,_,w)      ->
       let c = match k with Flow.Con(_,c) -> c | _ -> "" in
       VCon(c, match w with Some w -> valu env w | None -> VUnit)
    | Rec(k,fs)       -> build env v k (List.map (fun (i,v) -> (i, valu env v)) fs)

  and number env v = match deref (valu env v) with
    | VNum n -> n
    | _      -> raise (Stop "bad number")

  and term : env -> term -> (value -> value) -> value = fun env t k -> match t with
    | Valu v       -> k (valu env v)
    | Let(x,t,u)   -> term env t (fun v -> term (I.add x.id v env) u k)
    | Fix(x,v)     ->
       let r = ref VUnit in
       r := valu (I.add x.id (VRef r) env) v; k !r
    | Save l       -> term (I.add l.arg.id (VSav k) env) l.body k
    | Delm l       -> k (term env l.body (fun v -> v))
    | Rest(x,t)    ->
       term env t (fun v ->
         match I.find x.id env with VSav k -> k v | _ -> raise (Stop "bad restore"))
    | Prnt _       -> k VUnit
    | Clock _      -> let n = !clock in clock := VCon("S", n); k n
    | Ext(e,_)     -> raise (C_function e.code)
    | Oper(kd,o,vs,l) ->
       let r = match Prim.eval kd o (List.map (number env) vs) with
         | Some (Prim.Numb n) -> VNum n
         | Some (Prim.Bool b) ->
            let (t, f) = Option.get l in valu env (if b then t else f)
         | None               -> raise (Stop "bad operation")
       in
       k r
    | Arr(_,kd,o,vs,_) ->
       let get i = deref (valu env (List.nth vs i)) in
       let numb i = match get i with VNum n -> n | _ -> raise (Stop "bad number") in
       let arr i = match get i with VTab t -> t | _ -> raise (Stop "bad array") in
       let call f v = apply f [v] (fun v -> v) in
       let make lo t = table (if t = [||] then 1L else lo) t in
       let size i = Int64.to_int (Prim.size kd (numb i) (numb (i+1))) in
       let index t i = Int64.to_int (Int64.sub i t.lo) in
       k (match o with
          | Make    -> make (numb 0) (Array.make (size 0) (get 2))
          | New     -> ignore (arr 0); make (numb 1) (Array.make (size 1) VUnit)
          | Init    ->
             let f i = call (get 2) (VNum (Int64.add (numb 0) (Int64.of_int i))) in
             make (numb 0) (Array.init (size 0) f)
          | Min     -> VNum (arr 0).lo
          | Max     ->
             let t = arr 0 in VNum (Int64.add t.lo (Int64.of_int (Array.length t.cells - 1)))
          | In      ->
             let t = arr 0 in
             let i = index t (numb 1) in
             get (if 0 <= i && i < Array.length t.cells then 2 else 3)
          | Get     -> let t = arr 0 in cell t (index t (numb 1))
          | Set | Set_part ->
             let t = arr 0 in
             let i = index t (numb 1) in
             if reuse (List.hd vs) = None then
               (let cells = cells t in cells.(i) <- get 2; table t.lo cells)
             else
               let cells = Array.copy t.cells and age = Array.copy t.age in
               let j = t.start + i in
               cells.(i) <- get 2; t.total.(j) <- t.total.(j) + 1; age.(i) <- t.total.(j);
               VTab { t with cells; age }
          | Left | Right ->
             let t = arr 0 and m = numb 1 in
             let n = Array.length t.cells in
             let c = Int64.sub m t.lo in
             let c = if Int64.unsigned_compare c (Int64.of_int n) <= 0 then Int64.to_int c
                     else if Prim.compare_numb kd m t.lo < 0 then 0 else n in
             let (i, n) = if o = Left then (0, c) else (c, n - c) in
             VTab { t with lo = if n = 0 then 1L else Int64.add t.lo (Int64.of_int i)
                         ; cells = Array.sub t.cells i n; age = Array.sub t.age i n
                         ; start = t.start + i }
          | Join    ->
             let t = arr 0 and u = arr 1 in
             let n = Array.length t.cells in
             if n = 0 then VTab u else if u.cells = [||] then VTab t
             else if t.total == u.total && t.start + n = u.start then
               VTab { t with cells = Array.append t.cells u.cells
                           ; age = Array.append t.age u.age }
             else table t.lo (Array.append (cells t) (cells u))
          | Whole   -> VTab (arr 0)
          | Meets   -> raise (Stop "only for the proofs")
          | Modify  -> raise (C_function "with an array")
          | Map     -> let t = arr 1 in table t.lo (Array.map (call (get 0)) (cells t)))
    | Nat(v,_,_)   ->
       let rec fn n acc = if n = 0L then acc else fn (Int64.pred n) (VCon("S", acc)) in
       k (fn (number env v) (VCon("Zero", VUnit)))
    | Fail s       -> raise (Stop s)
    | Proj(_,v,l)  ->
       (match deref (valu env v) with
        | VRec r ->
           let i = Layout.field info.layout r.node l in
           if version r.block i <> List.assoc i r.seen then stats.errors <- stats.errors + 1;
           k (List.assoc i r.values)
        | _      -> raise (Stop "bad projection"))
    | Case(_,v,bs) ->
       (match deref (valu env v) with
        | VCon(c,v) ->
           let (_,x,t) = List.find (fun (c',_,_) -> c = c') bs in
           term (I.add x.id v env) t k
        | _         -> raise (Stop "bad case"))
    | Appl(t,args) ->
       let rec eval args vs = match args with
         | []       -> term env t (fun f -> apply f vs k)
         | (_,u)::l -> term env u (fun v -> eval l (v::vs))
       in
       eval (List.rev args) []

  and apply f vs k = match vs with
    | []    -> k f
    | v::vs ->
       match deref f with
       | VFun(l,env)   -> term (I.add l.arg.id v !env) l.body (fun f -> apply f vs k)
       | VLaz(l,env,r) ->
          let v = match !r with
            | Some v -> v
            | None   -> let v = term !env l.body (fun v -> v) in r := Some v; v
          in
          apply v vs k
       | _             -> raise (Stop "bad application")
  in
  List.iter (fun g -> ignore (glob g)) (List.rev !(info.defs));
  stats

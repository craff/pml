(** Intermediate language of the compiler, and its translation from the terms. *)

open Bindlib
open Ast
open Eval

(** {5 Intermediate language} *)

(** Values that are known before the execution. *)
type const =
  | CUnit                  (** also for dead values *)
  | CAtom of int
  | CClos of string        (** constant closure of a function *)
  | CCode of string        (** address of a function *)
  | CGlob of string * string (** file and name of a global variable *)
  | CNum  of Prim.kind * int64 (** machine integer *)
  | CData of int           (** block computed by the compiler, see [Constants] *)
  | CMark of Prim.kind     (** instead of a value, when there is a raw integer *)

type var =
  { id            : int
  ; name          : string
  ; mutable const : const option }

type valu =
  | Var  of var
  | Glob of glob
  | Lam  of lam
  | Con  of Flow.t * int * valu option
  | Rec  of Flow.t * (int * valu) list (** live fields with their positions *)
  | Num  of Prim.kind * int64          (** machine integer *)
  | Tab  of int * Prim.kind * int64 * valu list
  (** array: a number for its construction, first index, elements *)
  | Unit                               (** or dead value *)

and lam =
  { node        : Flow.t
  ; arg         : var
  ; body        : term
  ; laz         : laz
  ; mutable fun_name : string (** name of its definition *)
  ; mutable fvs : var list option }

and term =
  | Valu  of valu
  | Appl  of term * (Flow.t * term) list (** first argument first *)
  | Let   of var * term * term
  | Fix   of var * valu
  | Save  of lam
  | Rest  of var * term
  | Delm  of lam
  | Proj  of Flow.t * valu * string
  | Case  of Flow.t * valu * (string * var * term) list
  | Prnt  of string
  | Clock of valu * valu (** zero, and its successor *)
  | Oper  of Prim.kind * Prim.op * valu list * (valu * valu) option
  (** for a test, the values of [true] and [false] *)
  | Ext   of Prim.extern * (int * valu) list (** function of C, with a number for each array *)
  | Arr   of int * Prim.kind * Prim.array_op * valu list * Flow.t
  (** operation on arrays, with a number, and the node to apply a function *)
  | Nat   of valu * valu * valu (** machine integer, zero, and its successor *)
  | Fail  of string

and glob =
  { gname          : string
  ; gfile          : string
  ; gpos           : int
  ; gterm          : term
  ; mutable gconst : const option }

let new_id = let c = ref 0 in fun () -> incr c; !c

let ascii s =
  let fn c = match c with 'a'..'z' | 'A'..'Z' | '0'..'9' -> c | _ -> '_' in
  String.map fn s

let new_var name = { id = new_id (); name; const = None }
let vname x = Printf.sprintf "%s_%d" (ascii x.name) x.id

let lam fun_name node arg body =
  { node; arg; body; laz = NoLz; fun_name; fvs = None }

(** {5 Free variables, constants excluded} *)

let rec fvs_valu v acc = match v with
  | Var x        -> if x.const <> None || List.memq x acc then acc else x :: acc
  | Lam l        -> fvs_lam l acc
  | Con(_,_,Some v) -> fvs_valu v acc
  | Rec(_,fs)    -> List.fold_left (fun acc (_,v) -> fvs_valu v acc) acc fs
  | Tab(_,_,_,l) -> List.fold_left (fun acc v -> fvs_valu v acc) acc l
  | Con(_,_,None)
  | Glob _
  | Num _
  | Unit         -> acc

(* The result is kept, and the variables that became constants are removed. *)
and fvs_lam l acc =
  let xs = match l.fvs with
    | Some xs -> xs
    | None    -> let xs = remove [l.arg] (fvs_term l.body []) in
                 l.fvs <- Some xs; xs
  in
  List.fold_left (fun acc x -> fvs_valu (Var x) acc) acc xs

and remove ys xs = List.filter (fun x -> not (List.memq x ys)) xs

and under ys f acc =
  List.fold_left (fun acc x -> fvs_valu (Var x) acc) acc (remove ys (f []))

and fvs_term t acc = match t with
  | Valu v        -> fvs_valu v acc
  | Appl(t,l)     ->
     List.fold_left (fun acc (_,u) -> fvs_term u acc) (fvs_term t acc) l
  | Let(x,t,u)    -> fvs_term t (under [x] (fvs_term u) acc)
  | Fix(x,v)      -> under [x] (fvs_valu v) acc
  | Save l
  | Delm l        -> fvs_lam l acc
  | Rest(x,t)     -> fvs_valu (Var x) (fvs_term t acc)
  | Proj(_,v,_)   -> fvs_valu v acc
  | Case(_,v,bs)  ->
     let fn acc (_,x,t) = under [x] (fvs_term t) acc in
     List.fold_left fn (fvs_valu v acc) bs
  | Oper(_,_,vs,_) -> List.fold_left (fun acc v -> fvs_valu v acc) acc vs
  | Arr(_,_,_,vs,_) -> List.fold_left (fun acc v -> fvs_valu v acc) acc vs
  | Ext(_,vs)      -> List.fold_left (fun acc (_,v) -> fvs_valu v acc) acc vs
  | Nat(v,_,_)    -> fvs_valu v acc
  | Prnt _
  | Clock _
  | Fail _        -> acc

let closed l = fvs_lam l [] = []

(** {5 Translation} *)

type info =
  { live   : Live.t
  ; layout : Layout.t
  ; single : Flow.t -> bool (** records with one live field, replaced by this field *)
  ; class_ : Flow.t -> int (** constructions with the same uses *)
  ; users  : Flow.t -> Flow.t list
  ; terms  : value -> e_term
  ; globs  : (string * Flow.loc, glob) Hashtbl.t
  ; defs   : glob list ref (** definitions used by the program *)
  ; file   : string ref    (** file of the current definition *)
  ; name   : string ref    (** name of the current definition *)
  ; deps   : (string, string) Hashtbl.t (** files used by a file *)
  ; lams   : (Flow.t, lam) Hashtbl.t (** functions that are not in a redex *)
  ; apps   : (Flow.t, int) Hashtbl.t (** number of successive applications *)
  ; cons   : (Flow.t, valu option) Hashtbl.t (** arguments of constructors *)
  ; updates : (valu * var) list ref (** records with the old one, given by the user *)
  ; externs : Prim.extern list ref (** functions of C *)
  ; not_built : Flow.t list ref (** updates where the new value is the result of a call *)
  ; youngs : valu list ref (** those of [update young] *)
  ; values : (Flow.t, valu * const) Hashtbl.t
  (** constructions which are constants, from their nodes: see [value_const] *)
  ; annots : Annots.t (** annotations in the source *)
  ; erased : (var * Flow.t) list ref (** local variables with [#erased] *)
  ; copy   : int ref (** number of the current copy of a definition, or 0 *)
  ; copies : (Flow.t, Flow.t) Hashtbl.t (** copies of a function or of an application *)
  ; here   : (lam -> bool) ref (** see [Track.t] *)
  ; local  : (lam -> bool) ref (** see [Track.find_local] *)
  ; partial : (lam -> bool) ref (** see [Track.t] *)
  ; higher : (string * Flow.loc, int option) Hashtbl.t (** see [higher_order] *)
  ; no_callcc : Flow.t -> bool (** functions that do not use continuations, by typing *) }

(** The constant for this construction, if the compiler builds it. *)
let value_const : info -> valu -> const option = fun info v -> match v with
  | Con(k,_,Some _) | Rec(k,_) -> List.assq_opt v (Hashtbl.find_all info.values k)
  | _                          -> None

let alive info k p =
  try Hashtbl.find info.live.parts (k,p) with Not_found -> false

let index info c = try Layout.M.find c info.layout.constrs with Not_found -> 0

(** Is this function only a name for an operation on machine integers or arrays, possibly
    with proofs or an update? There is a copy for each application, so that the analyses of
    the updates and of the representation of the elements do not mix all of them. *)
let rec is_operation info t = match t with
  | TValu(VLAbs(_,b))                                -> is_operation info (snd (unbind b))
  | TAppl(k,TValu(VLAbs(_,b)),_) when not (alive info k "arg") ->
     is_operation info (snd (unbind b))
  | TOper(_,_,l,_)                                   ->
     List.for_all (function VVari _ -> true | _ -> false) l
  | TAppl(_,TValu(VLAbs(_,b)),TValu(VVari _)) when Live.is_update b ->
     is_operation info (snd (unbind b))
  | TAppl(_,t,TValu(VVari _ | VVdef _ | VNumb _))     -> is_operation info t
  | TValu(VVdef d)                                   -> is_operation info (info.terms d)
  | _                                                -> false

(** The node [k] in the copy [n]. *)
let copy_node info n k =
  if n = 0 || k = Flow.Non then k else
    let c = Flow.Copy(k, n) in
    if not (List.mem c (Hashtbl.find_all info.copies k)) then Hashtbl.add info.copies k c; c

let node info k = copy_node info !(info.copy) k

(** The parts of a term which are in the program. *)
let live_parts info t =
  let body b = snd (unbind b) in
  match t with
  | TValu(VLAbs(k,b))                                 -> if alive info k "body" then [body b] else []
  | TValu(VLazy(k,_,{ contents = Frz t }))            -> if alive info k "body" then [t] else []
  | TValu(VCons(k,c,v))                               -> if alive info k c then [TValu v] else []
  | TValu(VReco(k,m))                                 ->
     A.fold (fun l v acc -> if alive info k l then TValu v :: acc else acc) m []
  | TAppl(k,t,u)                                      -> if alive info k "arg" then [t;u] else [t]
  | TFrce(_,t) | TName(_,t) | TDelm t                 -> [t]
  | TFixY b                                           -> [TValu (body b)]
  | TMAbs b                                           -> [body b]
  | TCase(k,v,m)                                      ->
     let bs = List.filter (fun (c,_) -> alive info k c) (Live.branches m) in
     TValu v :: List.map (fun (_,b) -> body b) bs
  | TValu _ | TVari _ | TProj _ | TOper _ | TPrnt _
  | TClck _                                           -> []

(** If a definition is a function that applies one of its arguments, or that gives it to such
    a function: the size of the definition. *)
let rec higher_order info d =
  let id = Live.value_id d in
  try Hashtbl.find info.higher id with Not_found ->
    Hashtbl.add info.higher id None;
    let (size, higher) = (ref 0, ref false) in
    let is_param xs t = match t with
      | TValu(VVari x) -> List.mem (uid_of x) xs
      | _              -> false
    in
    let rec head t = match t with TAppl(_,t,_) -> head t | _ -> t in
    let rec fn xs t =
      incr size;
      (match t with
       | TAppl(_,t,u) ->
          let h = head t in
          if is_param xs h then higher := true;
          (match h with
           | TValu(VVdef d) when is_param xs u && higher_order info d <> None -> higher := true
           | _                                                                -> ())
       | _            -> ());
      List.iter (fn xs) (live_parts info t)
    in
    let rec params xs t = match t with
      | TFixY b           -> params xs (TValu (snd (unbind b)))
      | TValu(VLAbs(k,b)) when alive info k "body" ->
         let (x, t) = unbind b in params (uid_of x :: xs) t
      | _                 -> if xs <> [] then fn xs t
    in
    params [] (info.terms d);
    let res = if !higher then Some !size else None in
    Hashtbl.replace info.higher id res; res

(** There is a copy of these functions for each application, up to this size. *)
let max_copy = 1000

let rec operands t = match t with
  | TValu(VLAbs(_,b)) -> 1 + operands (snd (unbind b))
  | _                 -> 0

let rec valu info env v : valu = match v with
  | VVari(x)     -> Var(List.assoc (uid_of x) env)
  | VVdef(d)     -> use_glob info (glob info d)
  | VScis        -> Unit
  | VNumb(k,n)   -> Num(k,n)
  | VArry(k,n,t) -> Tab(new_id (), k, n, List.map (valu info env) (Array.to_list t))
  | VLAbs(k,b)   ->
     if alive info k "body" then add_lam info (func info env k b) else Unit
  | VLazy(k,z,r) ->
     begin
       match !r with
       | Frz t when alive info k "body" ->
          let l = lam !(info.name) (node info k) (new_var "_") (term info env t) in
          add_lam info { l with laz = z }
       | _ -> Unit
     end
  | VCons(k,c,v) ->
     let arg = if alive info k c then Some (valu info env v) else None in
     Hashtbl.add info.cons k arg;
     Con(k, index info c, arg)
  | VReco(k,m)   ->
     let fn l v fs =
       if alive info k l then
         (Layout.field info.layout k l, valu info env v) :: fs
       else fs
     in
     match A.fold fn m [] with
     | [] -> Unit
     | [(_,v)] when info.single k -> v
     | fs -> Rec(k,fs)

and use_glob info g =
  let f = !(info.file) in
  if f <> g.gfile && not (List.mem g.gfile (Hashtbl.find_all info.deps f)) then
    Hashtbl.add info.deps f g.gfile;
  Glob g

and add_lam info l = Hashtbl.add info.lams l.node l; Lam l

and func info env k b =
  let (x, t) = unbind b in
  let y = new_var (name_of x) in
  lam !(info.name) (node info k) y (term info ((uid_of x, y) :: env) t)

and term info env t : term = match t with
  | TVari(x)      -> Valu(Var(List.assoc (uid_of x) env))
  | TValu(v)      -> Valu(valu info env v)
  | TAppl _
  | TFrce _       -> appl info env [] t
  | TFixY(b)      ->
     let (x, v) = unbind b in
     let y = new_var (name_of x) in
     let v = valu info ((uid_of x, y) :: env) v in
     (match v with Lam l -> l.fun_name <- y.name | _ -> ());
     (match v with Var x when x == y -> Valu Unit | _ -> Fix(y, v))
  | TMAbs(b)      ->
     let (x, t) = unbind b in
     let y = new_var (name_of x) in
     Save(lam "save" Flow.Non y (term info ((uid_of x, y) :: env) t))
  | TName(s,t)    ->
     begin
       match s with
       | SVari(x) -> Rest(List.assoc (uid_of x) env, term info env t)
       | _        -> assert false
     end
  | TDelm(t)      -> Delm(lam "delim" Flow.Non (new_var "_") (term info env t))
  | TProj(k,v,l)  ->
     let v = valu info env v in
     if info.single k then Valu v else Proj(k, v, l)
  | TCase(k,v,m)  ->
     let fn (c,b) =
       let (x, t) = unbind b in
       let y = new_var (name_of x) in
       (c, y, term info ((uid_of x, y) :: env) t)
     in
     let bs = List.map fn (List.filter (fun (c,_) -> alive info k c) (Live.branches m)) in
     begin
       match bs with
       | [(_,y,t)] when not (alive info k "test") -> Let(y, Valu Unit, t)
       | _                                        -> Case(k, valu info env v, bs)
     end
  | TPrnt(s)      -> Prnt s
  | TOper(k,Prim.Array o,vs,p) ->
     let vs = List.map (valu info env) vs in
     begin
       match (o, vs) with
       | (Prim.In, _) ->
          let bool c = valu info env (VCons(Flow.Con(p,c), c, VReco(Flow.Non, A.empty))) in
          Arr(new_id (), k, o, vs @ [bool "true"; bool "false"], Flow.Non)
       | _            ->
          (* the uses of this operation have different functions *)
          let node = copy_node info (new_id ()) (Flow.App(p,"array")) in
          if o = Prim.Init || o = Prim.Map then Hashtbl.add info.apps node 1;
          Arr(new_id (), k, o, vs, node)
     end
  | TOper(kd,o,vs,p) ->
     let vs = List.map (valu info env) vs in
     let bool c = valu info env (VCons(Flow.Con(p,c), c, VReco(Flow.Non, A.empty))) in
     begin
       match (o, vs) with
       | (Prim.To_nat, [v])          ->
          Nat(v, valu info env zero, valu info env (succ zero))
       | (Prim.(Lt | Leq | Eq), _)   -> Oper(kd, o, vs, Some (bool "true", bool "false"))
       | (Prim.Extern e, _)          ->
          if not (List.mem e !(info.externs)) then info.externs := e :: !(info.externs);
          Ext(e, List.map (fun v -> (new_id (), v)) vs)
       | _                           -> Oper(kd, o, vs, None)
     end
  | TClck(_)      -> Clock(valu info env zero, valu info env (succ zero))

(* A term without free variables has a name, which may be a constant. *)
and name_closed t = match t with
  | Valu(Con(_,_,Some _) | Rec _)
  | Appl _ when fvs_term t [] = [] -> let x = new_var "cst" in Let(x, t, Valu(Var x))
  | _                              -> t

(* The arguments are evaluated from right to left, then the function. *)
and appl info env args t = match t with
  | TAppl(k,t,u) ->
     let u = if alive info k "arg" then name_closed (term info env u) else Valu Unit in
     appl info env ((node info k, u) :: args) t
  | TFrce(k,t)   -> appl info env ((node info k, Valu Unit) :: args) t
  | _            ->
     (* the last argument is evaluated first *)
     let close lets t =
       (* the function given to [array_init] or [array_map] has no other use *)
       let body v = match v with
         | Var y -> (match List.assq_opt y lets with Some (Valu(Lam _ as l)) -> l | _ -> v)
         | _     -> v
       in
       let (lets, t) = match t with
         | Arr(i,kd,(Prim.(Init | Map) as o),vs,k) ->
            let vs' = List.map body vs in
            let other (_,u) = match u with Valu l -> not (List.memq l vs') | _ -> true in
            (List.filter other lets, Arr(i,kd,o,vs',k))
         | _                                       -> (lets, t)
       in
       List.fold_left (fun t (y,u) -> Let(y,u,t)) t (List.rev lets)
     in
     (* the arguments of an operation do not need another name *)
     let rec redex ?(operation=false) env lets args t = match (t, args) with
       | (TValu(VLAbs(l,b)), (_,u)::args) when Live.is_update b ->
          let (x, t) = unbind b in
          let (y, lets) = match u with
            | Valu(Var y) -> (y, lets)
            | _           -> let y = new_var "old" in (y, (y,u) :: lets)
          in
          let t = redex ((uid_of x, y) :: env) [] args t in
          let update v =
            info.updates := (v, y) :: !(info.updates);
            if Live.is_young b then info.youngs := v :: !(info.youngs)
          in
          (* the variables [ys] are equal to [y] *)
          let rec add ys t = match t with
            | Let(z,Valu(Var x),t) when List.memq x ys -> add (z::ys) t
            | Let(_,_,t)                               -> add ys t
            | Valu(Rec _ as v)
            | Valu(Con(_,_,Some(Rec _ as v)))          -> update v
            (* the first argument identifies an update of an array *)
            | Arr(_,_,Prim.(Set | Set_part | Modify),(Var x as v)::_,_) when List.memq x ys -> update v
            | Case(_,_,l)                              -> List.iter (fun (_,_,t) -> add ys t) l
            | Appl _                                   -> info.not_built := l :: !(info.not_built)
            (* nothing to write: an atom, or the only field that is used *)
            | _                                        -> ()
          in
          add [y] t;
          (* the closures that contain the update must capture its old record *)
          close lets (Let(new_var "old", Valu(Var y), t))
       | (TValu(VLAbs(l,b)), (_,u)::args) ->
          let (x, t) = unbind b in
          (match u with
           | Valu(Var y) when operation ->
              redex ~operation ((uid_of x, y) :: env) lets args t
           | _           ->
              let y = new_var (name_of x) in
              if Annots.has info.annots "erased" l then info.erased := (y, l) :: !(info.erased);
              redex ~operation ((uid_of x, y) :: env) ((y,u) :: lets) args t)
       | (TAppl(k,t,u), args) when operation ->
          let u = if alive info k "arg" then term info env u else Valu Unit in
          redex ~operation env lets ((node info k, u) :: args) t
       | (TValu(VVdef d), args) when args <> [] && is_operation info (info.terms d)
                                     && operands (info.terms d) <= List.length args ->
          redex ~operation:true env lets args (info.terms d)
       | _                                ->
          let n = List.length args in
          List.iteri (fun i (k,_) -> Hashtbl.add info.apps k (n - i)) args;
          let t = match t with
            | TValu(VVdef d) when args <> [] && small info d -> Valu(use_glob info (copy info d))
            | _                                              -> term info env t
          in
          let t = close lets t in
          if args = [] then t else Appl(t, args)
     in
     redex env [] args t

and glob info d =
  let id = Live.value_id d in
  try Hashtbl.find info.globs id with Not_found ->
    let g = definition info 0 d in
    Hashtbl.add info.globs id g; g

(* A copy of a definition, or the usual one for the number 0. *)
and definition info n d =
  let (name, (gfile, gpos, _)) = Live.value_id d in
  let (file, def, old) = (!(info.file), !(info.name), !(info.copy)) in
  info.file := gfile; info.name := name; info.copy := n;
  let gterm = term info [] (info.terms d) in
  info.file := file; info.name := def; info.copy := old;
  let gname = Printf.sprintf "%s_%d" (ascii name) (new_id ()) in
  let g = { gname; gfile; gpos; gterm; gconst = None } in
  info.defs := g :: !(info.defs); g

and small info d = match higher_order info d with
  | Some size -> size <= max_copy
  | None      -> false

and copy info d = definition info (new_id ()) d

(** The files with their definitions, after the files that they use. *)
let files : info -> (string * glob list) list = fun info ->
  let res = ref [] in
  let rec add f =
    if not (List.mem_assoc f !res) then
      begin
        List.iter add (Hashtbl.find_all info.deps f);
        let defs = List.filter (fun g -> g.gfile = f) !(info.defs) in
        let defs = List.sort (fun g h -> compare g.gpos h.gpos) defs in
        res := (f, defs) :: !res
      end
  in
  List.iter (fun g -> add g.gfile) !(info.defs);
  List.rev !res

(** {5 Constants} *)

let code_name l = Printf.sprintf "%s_%d" (ascii l.fun_name) l.arg.id
let clos_expr l = CClos (code_name l)
let glob_expr g = match g.gconst with
  | Some c -> c
  | None   -> CGlob (ascii g.gfile, g.gname)

let constant : valu -> const option = fun v -> match v with
  | Var x           -> x.const
  | Glob g          -> Some (glob_expr g)
  | Lam l           -> if closed l then Some (clos_expr l) else None
  | Con(_,n,None)   -> Some (CAtom n)
  | Num(k,n)        -> Some (CNum(k,n))
  | Unit            -> Some CUnit
  | Con(_,_,Some _)
  | Tab _
  | Rec _           -> None

(** A constant which is not a global variable: these variables may become constants. *)
let is_known c = match c with None | Some (CGlob _) -> false | Some _ -> true

(** Find the variables which are constants. The outer binders come first. *)
let rec find_const : term -> const option = fun t -> match t with
  | Valu v      -> let c = constant v in find_const_valu v; c
  | Fix(x,v)    ->
     begin
       match v with
       | Lam l when remove [x] (fvs_lam l []) = [] -> x.const <- Some (clos_expr l)
       | _                                         -> ()
     end;
     find_const_valu v; x.const
  | Let(x,t,u)  ->
     let c = find_const t in
     if not (is_known x.const) then x.const <- c; ignore (find_const u); None
  | Appl(t,l)   ->
     ignore (find_const t);
     List.iter (fun (_,u) -> ignore (find_const u)) l; None
  | Save l
  | Delm l      -> find_const_valu (Lam l); None
  | Rest(_,t)   -> ignore (find_const t); None
  | Proj(_,v,_) -> find_const_valu v; None
  | Case(_,v,l) ->
     find_const_valu v;
     List.iter (fun (_,_,t) -> ignore (find_const t)) l; None
  | Prnt _
  | Clock _
  | Oper _
  | Nat _
  | Fail _      -> None
  | Arr(_,_,_,vs,_) -> List.iter find_const_valu vs; None
  | Ext(_,vs)       -> List.iter (fun (_,v) -> find_const_valu v) vs; None

and find_const_valu v = match v with
  | Lam l         -> ignore (find_const l.body)
  | Con(_,_,Some v) -> find_const_valu v
  | Rec(_,fs)     -> List.iter (fun (_,v) -> find_const_valu v) fs
  | Tab(_,_,_,l)  -> List.iter find_const_valu l
  | Var _
  | Glob _
  | Con(_,_,None)
  | Num _
  | Unit          -> ()

(** {5 Arity of functions} *)

(** Number of successive abstractions. *)
let rec depth l = match l.body with
  | Valu(Lam l') when l.laz = NoLz && l'.laz = NoLz -> 1 + depth l'
  | _                                         -> 1

type calls =
  { arity : Flow.t -> int       (** number of arguments taken together *)
  ; funs  : Flow.t -> lam list  (** all the functions of an application *)
  ; known : Flow.t -> lam option (** the function, if there is only one *)
  ; by_address : lam -> bool
  (** Is the address of the code read in the closure ? Otherwise it is not written: LLVM can
      inline a function which is only called once if its address is not used. *) }

(** Representative of the connected component of a node. *)
let components : ('a * 'a) list -> 'a -> 'a = fun links ->
  let parent = Hashtbl.create 1001 in
  let rec repr k = match Hashtbl.find_opt parent k with
    | None   -> k
    | Some p -> let r = repr p in Hashtbl.replace parent k r; r
  in
  let fn (k,a) =
    let (p, q) = (repr k, repr a) in
    if p <> q then Hashtbl.replace parent p q
  in
  List.iter fn links; repr

(** The records that are used by the same projections must all have the same field, and no
    other one. *)
let single : Live.t -> (Flow.t * Flow.t) list -> Flow.t -> bool = fun live links ->
  let links = List.filter (function (Flow.Rec _, Flow.Prj _) -> true | _ -> false) links in
  let repr = components links in
  let fields = Hashtbl.create 101 in
  let add k l =
    let ls = try Hashtbl.find fields (repr k) with Not_found -> [] in
    if not (List.mem l ls) then Hashtbl.replace fields (repr k) (l::ls)
  in
  let fn (k,l) live = match k with Flow.Rec _ when live -> add k l | _ -> () in
  Hashtbl.iter fn live.parts;
  List.iter (function (k, Flow.Prj(_,l)) -> add k l | _ -> ()) links;
  fun k -> match Hashtbl.find_opt fields (repr k) with Some [_] -> true | _ -> false

let nodes tbl = List.sort_uniq compare (List.of_seq (Hashtbl.to_seq_keys tbl))

(** Functions that may be used by the same application must take the same number
    of arguments, and all the applications must give them: this is the minimum
    for each connected component of the graph. *)
let calls : info -> calls = fun info ->
  let funs = Hashtbl.create 1001 in
  let fn k =
    let us = List.filter (Hashtbl.mem info.apps) (info.users k) in
    List.map (fun a -> Hashtbl.add funs a k; (k,a)) us
  in
  let repr = components (List.concat_map fn (nodes info.lams)) in
  let mins = Hashtbl.create 1001 in
  let add k n =
    let k = repr k in
    match Hashtbl.find_opt mins k with
    | Some m when m <= n -> ()
    | _                  -> Hashtbl.replace mins k n
  in
  Hashtbl.iter (fun k l -> add k (depth l)) info.lams;
  Hashtbl.iter add info.apps;
  let funs a =
    List.concat_map (Hashtbl.find_all info.lams) (Hashtbl.find_all funs a)
  in
  let known a = match funs a with [l] -> Some l | _ -> None in
  let by_address l =
    let apps = List.filter (Hashtbl.mem info.apps) (info.users l.node) in
    l.laz <> NoLz || l.node = Flow.Non || List.exists (fun a -> known a = None) apps
  in
  { arity = (fun k -> Hashtbl.find mins (repr k)); funs; known; by_address }

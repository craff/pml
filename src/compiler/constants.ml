(** Values computed by the compiler and written in the executable, instead of being built by
    the program: the global variables, the constructions without free variables, and the other
    terms of this sort which are given to a variable. The evaluation stops at anything that is not pure. *)

open Extra
open Ir

(** Greatest size of all these values, in kilobytes. *)
let max_size = ref 1024

(** Bounds on the evaluation of a term: number of applications, and nested ones. *)
let max_steps = 200_000
let max_depth = 10_000

(** Blocks of the constants [CData]: constructor with its index, or record. *)
type block =
  | Cons   of Flow.t * int * const
  | Record of Flow.t * (int * const) list

type value = Value of const | Fun of lam * env
and env = (int * value) list

exception Stop

type t =
  { blocks : (int, block) Hashtbl.t
  ; globs  : (string, glob) Hashtbl.t
  ; lams   : (string, lam) Hashtbl.t   (** the functions [CClos] *) }

let create : info -> t = fun info ->
  let lams = Hashtbl.create 101 in
  Hashtbl.iter (fun _ l -> Hashtbl.replace lams (code_name l) l) info.lams;
  let globs = Hashtbl.create 101 in
  Hashtbl.iter (fun _ g -> Hashtbl.replace globs g.gname g) info.globs;
  { blocks = Hashtbl.create 101; globs; lams }

(** Evaluation of a term without free variables. Two equal blocks are the same. *)
let evaluate : info -> t -> term -> const option = fun info data ->
  let ids = Hashtbl.create 1001 in
  let globs = Hashtbl.create 101 in
  let steps = ref 0 in
  let block b =
    try CData (Hashtbl.find ids b) with Not_found ->
      let id = Hashtbl.length ids in
      Hashtbl.add ids b id; Hashtbl.add data.blocks id b; CData id
  in
  let contents c = match c with CData id -> Hashtbl.find data.blocks id | _ -> raise Stop in
  let get v = match v with Value c -> c | Fun _ -> raise Stop in
  let number c = match c with CNum(_,n) -> n | _ -> raise Stop in
  let rec valu env v = match v with
    | Var x             ->
       (match (List.assoc_opt x.id env, x.const) with
        | (Some v, _)                 -> v
        | (_, Some (CGlob(_,g)))      -> Value (glob (Hashtbl.find data.globs g))
        | (_, Some c)                 -> Value c
        | (None, None)                -> raise Stop)
    | Glob g            -> Value (glob g)
    | Unit              -> Value CUnit
    | Num(k,n)          -> Value (CNum(k,n))
    | Con(_,n,None)     -> Value (CAtom n)
    | Con(k,n,Some v)   -> Value (block (Cons(k, n, get (valu env v))))
    | Rec(k,fs)         ->
       Value (block (Record(k, List.map (fun (i,v) -> (i, get (valu env v))) fs)))
    | Lam l             -> if l.laz <> Ast.NoLz then raise Stop else Fun(l, env)
    | Tab _             -> raise Stop

  and glob g = match g.gconst with
    | Some c when is_known g.gconst -> c
    | _                             ->
       match Hashtbl.find_opt globs g.gname with
       | Some (Some c) -> c
       | Some None     -> raise Stop
       | None          ->
          Hashtbl.add globs g.gname None;
          let c = get (term 0 [] g.gterm) in
          Hashtbl.replace globs g.gname (Some c); c

  and term depth env t = match t with
    | Valu v           -> valu env v
    | Let(x,t,u)       ->
       let v = match x.const with
         | Some c when is_known x.const -> Value c
         | _                            -> term (depth + 1) env t
       in
       term depth ((x.id, v) :: env) u
    | Fix({ const = Some c; _ }, _) -> Value c
    | Proj(_,v,l)      ->
       (match contents (get (valu env v)) with
        | Record(k,fs) -> Value (List.assoc (Layout.field info.layout k l) fs)
        | Cons _       -> raise Stop)
    | Case(_,v,bs)     ->
       let (n, arg) = match get (valu env v) with
         | CAtom n -> (n, CUnit)
         | c       -> match contents c with Cons(_,n,c) -> (n, c) | Record _ -> raise Stop
       in
       (match List.find_opt (fun (s,_,_) -> index info s = n) bs with
        | Some (_,x,t) -> term depth ((x.id, Value arg) :: env) t
        | None         -> raise Stop)
    | Oper(k,o,vs,res) ->
       let bool b = match res with
         | Some (t,f) -> valu env (if b then t else f)
         | None       -> raise Stop
       in
       (match Prim.eval k o (List.map (fun v -> number (get (valu env v))) vs) with
        | Some (Prim.Numb n) -> Value (CNum(Prim.result k o, n))
        | Some (Prim.Bool b) -> bool b
        | None               -> raise Stop)
    | Appl(t,args)     ->
       (* the last argument is the first one to be evaluated, as in the program *)
       let args = List.fold_right (fun (_,u) l -> term (depth + 1) env u :: l) args [] in
       List.fold_left (apply depth) (term (depth + 1) env t) args
    | Nat _ | Fix _ | Save _ | Rest _ | Delm _ | Prnt _ | Clock _ | Arr _ | Ext _ | Fail _ ->
       raise Stop

  and apply depth f v =
    incr steps;
    if !steps > max_steps || depth > max_depth then raise Stop;
    match f with
    | Fun(l,env)      -> term (depth + 1) ((l.arg.id, v) :: env) l.body
    | Value (CClos f) ->
       (match Hashtbl.find_opt data.lams f with
        | Some l when l.laz = Ast.NoLz -> term (depth + 1) [(l.arg.id, v)] l.body
        | _                            -> raise Stop)
    | Value _         -> raise Stop
  in
  fun t ->
    steps := 0;
    try Some (get (term 0 [] t)) with Stop | Not_found -> None

(** Number of bytes of the new blocks in a constant, which are added to the table. *)
let size : t -> (int, unit) Hashtbl.t -> const -> int = fun data seen c ->
  let rec fn todo n = match todo with
    | []                                                -> 8 * n
    | CData id :: l when not (Hashtbl.mem seen id) ->
       Hashtbl.add seen id ();
       (match Hashtbl.find data.blocks id with
        | Cons(_,_,c)   -> fn (c::l) (n + 2)
        | Record(_,fs)  -> fn (List.map snd fs @ l) (n + 1 + List.length fs))
    | _ :: l                                            -> fn l n
  in
  fn [c] 0

(** Find the constants, the smallest ones first. The result gives functions that add and
    remove those which are not global variables: the program may update them. *)
let find : info -> t -> glob list -> ((unit -> unit) * (unit -> unit)) list = fun info data defs ->
  let evaluate = evaluate info data in
  let found = ref [] in
  let add set t = match evaluate t with
    | Some c -> found := (size data (Hashtbl.create 11) c, set, c) :: !found; true
    | None   -> false
  in
  let locals = ref [] in
  let local add remove = add (); locals := (add, remove) :: !locals in
  let value k v c =
    local (fun () -> Hashtbl.add info.values k (v, c))
      (fun () ->
        let l = List.filter (fun (w,_) -> w != v) (Hashtbl.find_all info.values k) in
        while Hashtbl.mem info.values k do Hashtbl.remove info.values k done;
        List.iter (Hashtbl.add info.values k) l) in
  let is_update v = match v with
    | Con(_,_,Some v) | v -> List.mem_assq v !(info.updates) in
  let rec term t = match t with
    | Let(x,t,u)     ->
       let set c = local (fun () -> x.const <- Some c) (fun () -> x.const <- None) in
       let is_value = match t with Valu(Var _ | Glob _ | Lam _) -> true | _ -> false in
       if is_known x.const || is_value || fvs_term t [] <> [] || not (add set t) then term t;
       term u
    | Valu v
    | Fix(_,v)
    | Proj(_,v,_)    -> valu v
    | Appl(t,l)      -> term t; List.iter (fun (_,u) -> term u) l
    | Save l
    | Delm l         -> term l.body
    | Rest(_,t)      -> term t
    | Case(_,v,l)    -> valu v; List.iter (fun (_,_,t) -> term t) l
    | Arr(_,_,_,l,_) -> List.iter valu l
    | Ext(_,l)       -> List.iter (fun (_,v) -> valu v) l
    | Oper _ | Nat _ | Prnt _ | Clock _ | Fail _ -> ()
  and valu v = match v with
    | Lam l           -> term l.body
    (* a record written in an old one *)
    | (Rec(_,fs) | Con(_,_,Some (Rec(_,fs)))) when is_update v ->
       List.iter (fun (_,v) -> valu v) fs
    | (Con(k,_,Some _) | Rec(k,_)) when fvs_valu v [] = [] && add (value k v) (Valu v) -> ()
    | Con(_,_,Some v) -> valu v
    | Rec(_,fs)       -> List.iter (fun (_,v) -> valu v) fs
    | Tab(_,_,_,l)    -> List.iter valu l
    | Var _ | Glob _ | Con(_,_,None) | Num _ | Unit -> ()
  in
  let glob g =
    if is_known g.gconst || not (add (fun c -> g.gconst <- Some c) g.gterm) then term g.gterm in
  if !max_size > 0 then List.iter glob defs;
  let seen = Hashtbl.create 1001 in
  let total = ref 0 in
  let choose (n, set, c) =
    if !total + n <= 1024 * !max_size then (total := !total + size data seen c; set c) in
  List.iter choose (List.stable_sort (fun (n,_,_) (m,_,_) -> compare n m) (List.rev !found));
  !locals

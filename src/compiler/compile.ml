(** Compilation to C. Every value is a word. The flow graph gives the live code,
    the positions of the fields and the functions that an application may call. *)

open Extra
open Bindlib
open Ast

(** Name of the executable, or of the C file, when compiling. *)
let output : string option ref = ref None

(** True for the file given on the command line, when compiling. *)
let is_root () = !output <> None && match !Env.parents with
  | [_] -> true
  | _   -> false

(** Definitions of the root file, last first. *)
let roots : value list ref = ref []

(** {5 Intermediate language} *)

(** Values that are known before the execution. *)
type const =
  | CUnit                  (** also for dead values *)
  | CAtom of int
  | CHead of int * int     (** header: index of the constructor, size *)
  | CClos of string        (** constant closure of a function *)
  | CCode of string        (** address of a function *)
  | CGlob of string * string (** file and name of a global variable *)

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

(** {5 Translation} *)

type info =
  { live   : Live.t
  ; layout : Layout.t
  ; users  : Flow.t -> Flow.t list
  ; terms  : value -> e_term
  ; globs  : (string * Flow.loc, glob) Hashtbl.t
  ; defs   : glob list ref (** definitions used by the program *)
  ; file   : string ref    (** file of the current definition *)
  ; name   : string ref    (** name of the current definition *)
  ; deps   : (string, string) Hashtbl.t (** files used by a file *)
  ; lams   : (Flow.t, lam) Hashtbl.t (** functions that are not in a redex *)
  ; apps   : (Flow.t, int) Hashtbl.t (** number of successive applications *)
  ; cons   : (Flow.t, valu option) Hashtbl.t (** arguments of constructors *) }

let alive info k p =
  try Hashtbl.find info.live.parts (k,p) with Not_found -> false

let index info c = try Layout.M.find c info.layout.constrs with Not_found -> 0

let rec valu info env v : valu = match v with
  | VVari(x)     -> Var(List.assoc (uid_of x) env)
  | VVdef(d)     ->
     let g = glob info d in
     let f = !(info.file) in
     if f <> g.gfile && not (List.mem g.gfile (Hashtbl.find_all info.deps f)) then
       Hashtbl.add info.deps f g.gfile;
     Glob g
  | VScis        -> Unit
  | VLAbs(k,b)   ->
     if alive info k "body" then add_lam info (func info env k b) else Unit
  | VLazy(k,z,r) ->
     begin
       match !r with
       | Frz t when alive info k "body" ->
          let l = lam !(info.name) k (new_var "_") (term info env t) in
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
     | fs -> Rec(k,fs)

and add_lam info l = Hashtbl.add info.lams l.node l; Lam l

and func info env k b =
  let (x, t) = unbind b in
  let y = new_var (name_of x) in
  lam !(info.name) k y (term info ((uid_of x, y) :: env) t)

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
     Fix(y, v)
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
  | TProj(k,v,l)  -> Proj(k, valu info env v, l)
  | TCase(k,v,m)  ->
     let v = valu info env v in
     let fn c b l =
       if alive info k c then
         let (x, t) = unbind b in
         let y = new_var (name_of x) in
         (c, y, term info ((uid_of x, y) :: env) t) :: l
       else l
     in
     Case(k, v, A.fold fn m [])
  | TPrnt(s)      -> Prnt s
  | TClck(_)      -> Fail "the clock is not implemented"

(* The arguments are evaluated from right to left, then the function. *)
and appl info env args t = match t with
  | TAppl(k,t,u) -> appl info env ((k, term info env u) :: args) t
  | TFrce(k,t)   -> appl info env ((k, Valu Unit) :: args) t
  | _            ->
     let rec redex env lets args t = match (t, args) with
       | (TValu(VLAbs(_,b)), (_,u)::args) ->
          let (x, t) = unbind b in
          let y = new_var (name_of x) in
          redex ((uid_of x, y) :: env) ((y,u) :: lets) args t
       | _                                ->
          let n = List.length args in
          List.iteri (fun i (k,_) -> Hashtbl.add info.apps k (n - i)) args;
          let t = term info env t in
          (* the last argument is evaluated first *)
          let t = List.fold_left (fun t (y,u) -> Let(y,u,t)) t (List.rev lets) in
          if args = [] then t else Appl(t, args)
     in
     redex env [] args t

and glob info d =
  let (name, (gfile, gpos, _)) as id = Live.value_id d in
  try Hashtbl.find info.globs id with Not_found ->
    let (file, def) = (!(info.file), !(info.name)) in
    info.file := gfile; info.name := name;
    let gterm = term info [] (info.terms d) in
    info.file := file; info.name := def;
    let gname = Printf.sprintf "%s_%d" (ascii name) (new_id ()) in
    let g = { gname; gfile; gpos; gterm; gconst = None } in
    Hashtbl.add info.globs id g;
    info.defs := g :: !(info.defs); g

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

(** {5 Free variables, constants excluded} *)

let rec fvs_valu v acc = match v with
  | Var x        -> if x.const <> None || List.memq x acc then acc else x :: acc
  | Lam l        -> fvs_lam l acc
  | Con(_,_,Some v) -> fvs_valu v acc
  | Rec(_,fs)    -> List.fold_left (fun acc (_,v) -> fvs_valu v acc) acc fs
  | Con(_,_,None)
  | Glob _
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
  | Prnt _
  | Fail _        -> acc

let closed l = fvs_lam l [] = []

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
  | Unit            -> Some CUnit
  | Con(_,_,Some _)
  | Rec _           -> None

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
  | Let(x,t,u)  -> x.const <- find_const t; ignore (find_const u); None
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
  | Fail _      -> None

and find_const_valu v = match v with
  | Lam l         -> ignore (find_const l.body)
  | Con(_,_,Some v) -> find_const_valu v
  | Rec(_,fs)     -> List.iter (fun (_,v) -> find_const_valu v) fs
  | Var _
  | Glob _
  | Con(_,_,None)
  | Unit          -> ()

(** {5 Arity of functions} *)

(** Number of successive abstractions. *)
let rec depth l = match l.body with
  | Valu(Lam l') when l.laz = NoLz && l'.laz = NoLz -> 1 + depth l'
  | _                                         -> 1

type calls =
  { arity : Flow.t -> int       (** number of arguments taken together *)
  ; known : Flow.t -> lam option (** the function, if there is only one *) }

(** Representative of the connected component of a node. *)
let components : (Flow.t * Flow.t) list -> Flow.t -> Flow.t = fun links ->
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
  let known a = match Hashtbl.find_all funs a with
    | [k] -> (match Hashtbl.find_all info.lams k with [l] -> Some l | _ -> None)
    | _   -> None
  in
  { arity = (fun k -> Hashtbl.find mins (repr k)); known }

(** {5 Representation of constructors} *)

(** Constructors with or without argument, in a case analysis. *)
type shape = Atoms | Blocks | Both

type constrs =
  { shape  : Flow.t -> string -> shape
  (** constructors that may reach a case *)
  ; tagged : Flow.t -> bool
  (** do the blocks contain the index of the constructor ? *)
  ; merged : Flow.t -> string -> bool
  (** is the argument a record written in the block of the constructor ? *) }

let constrs : info -> constrs = fun info ->
  let cases k =
    List.filter (function Flow.Cas _ -> true | _ -> false) (info.users k)
  in
  let name = function Flow.Con(_,c) -> c | _ -> assert false in
  let cons = List.filter (function Flow.Con _ -> true | _ -> false)
               (nodes info.cons) in
  let repr = components
               (List.concat_map (fun k -> List.map (fun u -> (k,u)) (cases k)) cons) in
  let shapes = Hashtbl.create 101 in
  let split = Hashtbl.create 101 in
  let fn k =
    let args = Hashtbl.find_all info.cons k in
    let add u arg =
      let s = if arg = None then Atoms else Blocks in
      match Hashtbl.find_opt shapes (u, name k) with
      | None              -> Hashtbl.add shapes (u, name k) s
      | Some r when r = s -> ()
      | Some _            -> Hashtbl.replace shapes (u, name k) Both
    in
    List.iter (fun u -> List.iter (add u) args) (cases k);
    let mergeable arg = match arg with
      | Some(Rec _) | None -> true
      | Some _             -> false
    in
    if not (List.for_all mergeable args) then
      Hashtbl.replace split (repr k, name k) ()
  in
  List.iter fn cons;
  let blocks = Hashtbl.create 101 in
  let tags = Hashtbl.create 101 in
  let fn (u,_) s =
    if s = Both || (s = Blocks && Hashtbl.mem blocks u) then
      Hashtbl.replace tags (repr u) ();
    if s = Blocks then Hashtbl.replace blocks u ()
  in
  Hashtbl.iter fn shapes;
  { shape  = (fun u c -> try Hashtbl.find shapes (u,c) with Not_found -> Both)
  ; tagged = (fun k -> Hashtbl.mem tags (repr k))
  ; merged = (fun k c -> not (Hashtbl.mem split (repr k, c))) }

(** Has a record, or the record read by a projection, a header with its size and
    the index of its constructor ? This is the same for all the records that may
    be used by the same projection. *)
let headers : info -> constrs -> Flow.t -> bool = fun info constrs ->
  let projs k =
    List.filter (function Flow.Prj _ -> true | _ -> false) (info.users k)
  in
  let recs = nodes info.layout.sizes in
  let repr = components
               (List.concat_map (fun k -> List.map (fun u -> (k,u)) (projs k)) recs) in
  let tbl = Hashtbl.create 101 in
  let add k = Hashtbl.replace tbl (repr k) () in
  (* the position of a field depends on the size *)
  let dyn u = Hashtbl.find_opt info.layout.projs u = Some None in
  List.iter (fun k -> if List.exists dyn (projs k) then add k) recs;
  let fn k arg = match (k, arg) with
    | (Flow.Con(_,c), Some(Rec(r,_))) ->
       if constrs.tagged k && constrs.merged k c then add r
    | _                               -> ()
  in
  Hashtbl.iter fn info.cons;
  fun k -> Hashtbl.mem tbl (repr k)

(** {5 Production of C} *)

let quote s =
  let b = Buffer.create 100 in
  let fn c = match c with
    | ' ' | '!' | '#'..'>' | '@'..'[' | ']'..'~' -> Buffer.add_char b c
    | _ -> Buffer.add_string b (Printf.sprintf "\\%03o" (Char.code c))
  in
  String.iter fn s; "\"" ^ Buffer.contents b ^ "\""

(** Position in the source: file, and line with column. *)
let position : Flow.loc -> string * string =
  let files = Hashtbl.create 11 in
  let read fn =
    try Hashtbl.find files fn with Not_found ->
      let txt = try
          let ch = open_in_bin fn in
          let txt = really_input_string ch (in_channel_length ch) in
          close_in ch; txt
        with Sys_error _ -> ""
      in
      Hashtbl.add files fn txt; txt
  in
  fun (fn, pos, _) ->
    let (line, col) = (ref 1, ref 0) in
    let count i c =
      if i < pos then
        if c = '\n' then (incr line; col := 0)
        else if Char.code c land 0xC0 <> 0x80 then incr col
    in
    String.iteri count (read fn);
    (fn, Printf.sprintf "%d:%d" !line !col)

(** Print lines of C with an indentation. *)
let indent : out_channel -> Buffer.t -> unit = fun ch b ->
  let depth = ref 0 in
  let fn l =
    let n = String.length l in
    if n > 0 && l.[0] = '}' then decr depth;
    if n > 0 then output_string ch (String.make (2 * !depth) ' ');
    output_string ch l; output_char ch '\n';
    if n > 0 && (l.[n-1] = '{' || (l.[n-1] = '/' && String.contains l '{' && l.[n-2] = '*'
                                        && not (String.contains l ';'))) then
      incr depth
  in
  List.iter fn (String.split_on_char '\n' (Buffer.contents b))

(** Variables that are used. *)
let used_vars : (string * glob list) list -> var -> bool = fun files ->
  let tbl = Hashtbl.create 1001 in
  let rec valu v = match v with
    | Var x           -> Hashtbl.replace tbl x.id ()
    | Lam l           -> term l.body
    | Con(_,_,Some v) -> valu v
    | Rec(_,fs)       -> List.iter (fun (_,v) -> valu v) fs
    | Con(_,_,None)
    | Glob _
    | Unit            -> ()
  and term t = match t with
    | Valu v
    | Fix(_,v)
    | Proj(_,v,_)     -> valu v
    | Appl(t,l)       -> term t; List.iter (fun (_,u) -> term u) l
    | Let(_,t,u)      -> term t; term u
    | Save l
    | Delm l          -> term l.body
    | Rest(x,t)       -> valu (Var x); term t
    | Case(_,v,l)     -> valu v; List.iter (fun (_,_,t) -> term t) l
    | Prnt _
    | Fail _          -> ()
  in
  List.iter (fun (_,defs) -> List.iter (fun g -> term g.gterm) defs) files;
  fun x -> Hashtbl.mem tbl x.id

(** {5 Low level code} *)

(** Operands: constants, or variables, which contain values. *)
type op = Cst of const | Loc of string

type callee =
  | Direct  of string
  | Closure of op          (** also the last argument *)
  | Runtime of string

type call =
  { fn    : callee
  ; args  : op list
  ; alloc : [ `Yes | `No | `Fun of string ]
  (** may this call allocate ? If it depends on a function, we give its name *)
  ; pos   : string    (** comment *) }

type instr =
  | Move  of string * op
  | Load  of string * op * int
  | Dyn   of string * op * int                 (** position modulo the size *)
  | Arg   of string * op                       (** if it may be atomic *)
  | Alloc of string * int * string * (int * op) list * string
  (** variable, size, kind, first fields, comment *)
  | Store of string * int * op
  | Call  of string option * call
  | Print of string
  | Lazy  of string * op                       (** set the value of a lazy block *)
  | Value of string * op                       (** get the value of a lazy block *)
  | Start of string                            (** computation of a lazy block *)
  | Spawn of string                            (** another thread may compute it *)

(** Index of the constructor of a value. *)
type tag =
  | Atoms_tag
  | Blocks_tag
  | Any_tag
  | Same_tag of int                            (** all the blocks have this index *)

type test =
  | Atomic  of op
  | Block   of op
  | Has_tag of tag * op * int * int          (** which one of two indices ? *)
  | Done    of op                              (** lazy value already computed *)
  | Taken   of op                              (** task taken by another thread *)

type code =
  | Ret    of op
  | Tail   of call
  | Yield  of op                               (** result of a [Join] *)
  | Seq    of instr * code
  | Join   of string * code * code
  | If     of (test * string * code) list * string * code
  (** with comments, and what to do if all the tests are false *)
  | Switch of tag * op * string * (int * string * code) list
  (** the last one is the default case *)
  | Abort  of string
  | Throw  of string * op

type c_fun =
  { name   : string
  ; params : string list
  ; env    : bool        (** is the closure an argument ? *)
  ; where  : string      (** comment *)
  ; code   : code
  ; closed : const option (** constant closure *)
  ; lazy_  : laz }

module S = Set.Make(String)

let ops l acc =
  List.fold_left (fun s o -> match o with Loc x -> S.add x s | Cst _ -> s) acc l

let print_const c = match c with
  | CUnit       -> "UNIT"
  | CAtom n     -> Printf.sprintf "ATOM(%d)" n
  | CHead(n,s)  -> Printf.sprintf "HEADER(%d, %d)" n s
  | CClos f     -> Printf.sprintf "(val)(%s_clos + 1)" f
  | CCode f     -> "(val)" ^ f
  | CGlob(f,x)  -> Printf.sprintf "%s.%s" f x

let print_op = function Cst c -> print_const c | Loc x -> x

let test_op t = match t with
  | Atomic o | Block o | Has_tag(_,o,_,_) | Done o | Taken o -> o

(** All the branches of a test. *)
let branches c = match c with
  | If(l,_,d)       -> List.map (fun (_,_,c) -> c) l @ [d]
  | Switch(_,_,_,l) -> List.map (fun (_,_,c) -> c) l
  | _               -> []

let map_branches f c = match c with
  | If(l,s,d)       -> If(List.map (fun (t,s,c) -> (t, s, f c)) l, s, f d)
  | Switch(t,o,s,l) -> Switch(t, o, s, List.map (fun (n,s,c) -> (n, s, f c)) l)
  | c               -> c

(** Operands of the tests. *)
let tested c = match c with
  | If(l,_,_)       -> List.map (fun (t,_,_) -> test_op t) l
  | Switch(_,o,_,_) -> [o]
  | _               -> []

let may_alloc : (string -> bool) -> call -> bool = fun allocates c ->
  match c.alloc with
  | `Yes   -> true
  | `No    -> false
  | `Fun f -> allocates f

(** Functions that may allocate, or call another one that may. *)
let allocating : c_fun list -> string -> bool = fun funs ->
  let tbl = Hashtbl.create 101 in
  let call = may_alloc (Hashtbl.mem tbl) in
  let rec code c = match c with
    | Seq(i,c)    ->
       (match i with
        | Alloc _   -> true
        | Call(_,c) -> call c
        | _         -> false) || code c
    | Tail c      -> call c
    | Join(_,c,d) -> code c || code d
    | If _ | Switch _ -> List.exists code (branches c)
    | Ret _ | Yield _ | Abort _ | Throw _ -> false
  in
  let rec fix () =
    let fn b f =
      if not (Hashtbl.mem tbl f.name) && code f.code then
        (Hashtbl.add tbl f.name (); true)
      else b
    in
    if List.fold_left fn false funs then fix ()
  in
  fix (); Hashtbl.mem tbl

(** Is a variable used by the code ? *)
let uses : string -> code -> bool = fun x c ->
  let op o = o = Loc x in
  let call c = List.exists op c.args in
  let rec code c = match c with
    | Ret o | Yield o -> op o
    | Tail c          -> call c
    | Seq(i,c)        -> instr i || code c
    | Join(_,c,d)     -> code c || code d
    | If _ | Switch _ -> List.exists op (tested c) || List.exists code (branches c)
    | Abort _         -> false
    | Throw(k,o)      -> k = x || op o
  and instr i = match i with
    | Move(_,o) | Load(_,o,_) | Dyn(_,o,_) | Arg(_,o) | Value(_,o) -> op o
    | Alloc(_,_,_,fs,_)       -> List.exists (fun (_,o) -> op o) fs
    | Store(y,_,o) | Lazy(y,o) -> y = x || op o
    | Call(_,c)               -> call c
    | Print _                 -> false
    | Start y | Spawn y       -> y = x
  in
  code c

(** Number of words allocated without any call. *)
let rec run c = match c with
  | Seq(Alloc(_,n,_,_,_),c)               -> n + 1 + run c
  | Seq((Call _ | Lazy _ | Print _),_)    -> 0
  | Seq(_,c)                              -> run c
  | _                                     -> 0

(** Fields are only read in the branches that use them. A read never moves after an
    allocation or a call that may allocate, because it would keep the block alive. *)
let rec sink : (string -> bool) -> code -> code = fun allocates c ->
  let sink = sink allocates in
  match c with
  | Seq((Load(x,_,_) | Dyn(x,_,_) | Arg(x,_)) as i, c) ->
     let c = sink c in
     if not (uses x c) then c else
     let rec push c = match c with
       | Seq((Load(_,o,_) | Dyn(_,o,_) | Arg(_,o) | Move(_,o)) as j, c)
            when o <> Loc x -> Option.map (fun c -> Seq(j,c)) (push c)
       | Seq(Call(_,cl) as j, c)
            when not (may_alloc allocates cl) && not (List.mem (Loc x) cl.args) ->
          Option.map (fun c -> Seq(j,c)) (push c)
       | Join(y,c,d) when not (uses x d) -> Option.map (fun c -> Join(y,c,d)) (push c)
       | If _ | Switch _ when not (List.mem (Loc x) (tested c))
                           && not (List.for_all (uses x) (branches c)) ->
          let fn c =
            if not (uses x c) then c else
              match push c with Some c -> c | None -> Seq(i,c)
          in
          Some (map_branches fn c)
       | _ -> None
     in
     (match push c with Some c -> c | None -> Seq(i,c))
  | Seq(i,c)    -> Seq(i, sink c)
  | Join(x,c,d) -> Join(x, sink c, sink d)
  | If _ | Switch _ -> map_branches sink c
  | Ret _ | Tail _ | Yield _ | Abort _ | Throw _ -> c

(** Print the code of a function. The result of [emit] is the set of the variables
    used by the code, and a function to print it. *)
let print_code : (string -> bool) -> (string -> bool) -> bool -> Buffer.t -> code -> unit =
  fun allocates has_top top b c ->
  let pr fmt = Printf.bprintf b fmt in
  let call c top =
    let args = List.map print_op c.args in
    let args = match c.alloc with
      | `Fun f when not (has_top f) -> args
      | _                           -> args @ [top]
    in
    let fn = match c.fn with
      | Direct f | Runtime f -> f
      | Closure o            ->
         let types = String.concat ", " (List.map (fun _ -> "val") c.args) in
         Printf.sprintf "((val (*)(%s, val *))F(%s)[0])" types (print_op o)
    in
    Printf.sprintf "%s(%s)" fn (String.concat ", " args)
  in
  (* [fn top] prints a call where the variables of [live] are kept *)
  let keep live fn =
    let live = S.elements live in
    match List.length live with
    | 0 -> fn "top"
    | n ->
       List.iteri (fun i x -> pr "top[%d] = %s;\n" i x) live;
       pr "top[%d] = FRAME(%d);\n" n n;
       fn (Printf.sprintf "top + %d" (n+1));
       List.iteri (fun i x -> pr "%s = top[%d];\n" x i) live
  in
  (* a function that does not allocate may have no [top] *)
  let top = if top then "top" else "0" in
  let rec emit : bool -> S.t -> code -> S.t * (unit -> unit) =
    fun reserved after c -> match c with
    | Ret o        -> (ops [o] S.empty, fun () -> pr "return %s;\n" (print_op o))
    | Tail c       ->
       (ops c.args S.empty, fun () -> pr "return %s;%s\n" (call c top) c.pos)
    | Yield _      -> assert false
    | Abort s      -> (S.empty, fun () -> pr "pml_abort(%s);\n" (quote s))
    | Throw(k,o)   ->
       (ops [Loc k; o] S.empty, fun () -> pr "restore(%s, %s);\n" k (print_op o))
    | Join(x,c,d)  ->
       let (ld, pd) = emit false after d in
       let (lc, pc) = emit_to x (S.remove x ld) c in
       (lc, fun () -> pr "val %s;\n{\n" x; pc (); pr "}\n"; pd ())
    | If _
    | Switch _     -> switch true c (emit false after)
    | Seq(i,c)     -> seq reserved i c (fun r c -> emit r after c)

  (* the result goes to the variable [x], [after] is what is used after *)
  and emit_to x after c = match c with
    | Yield o      -> (ops [o] after, fun () -> pr "%s = %s;\n" x (print_op o))
    | Seq(i,c)     -> seq false i c (fun _ c -> emit_to x after c)
    | Join(y,c,d)  ->
       let (ld, pd) = emit_to x after d in
       let (lc, pc) = emit_to y (S.remove y ld) c in
       (lc, fun () -> pr "val %s;\n{\n" y; pc (); pr "}\n"; pd ())
    | If _
    | Switch _     -> switch false c (emit_to x after)
    | Ret _ | Tail _ -> assert false
    | Abort _ | Throw _ -> emit false after c

  and switch final code emit =
    let used = ops (tested code) S.empty in
    let tag t o =
      let x = print_op o in
      match t with
      | Atoms_tag  -> Printf.sprintf "ATOM_INDEX(%s)" x
      | Blocks_tag -> Printf.sprintf "BLOCK_INDEX(%s)" x
      | Any_tag    -> Printf.sprintf "INDEX(%s)" x
      | Same_tag n -> Printf.sprintf "(IS_ATOMIC(%s) ? ATOM_INDEX(%s) : %d)" x x n
    in
    let test t = match t with
      | Atomic o       -> Printf.sprintf "IS_ATOMIC(%s)" (print_op o)
      | Block o        -> Printf.sprintf "!IS_ATOMIC(%s)" (print_op o)
      | Has_tag(t,o,n,_) -> Printf.sprintf "%s == %d" (tag t o) n
      | Done o         -> Printf.sprintf "is_done(%s)" (print_op o)
      | Taken o        -> Printf.sprintf "!take_task(%s)" (print_op o)
    in
    let (e, l) = match code with
      | If(l,s,d)         ->
         let fn (t,s,c) =
           (Printf.sprintf "%s) {%s" (test t) (if s = "" then "" else " " ^ s), emit c) in
         (None, List.map fn l @ [(s, emit d)])
      | Switch(t,o,pos,l) ->
         let last = List.length l - 1 in
         let fn i (n,s,c) =
           let case = if i = last then "default" else Printf.sprintf "case %d" n in
           (Printf.sprintf "%s: { %s" case s, emit c)
         in
         (Some (Printf.sprintf "switch (%s) {%s" (tag t o) pos), List.mapi fn l)
      | _                 -> assert false
    in
    let live = List.fold_left (fun s (_,(l,_)) -> S.union s l) used l in
    let print () = match e with
      | None   ->
         let last = List.length l - 1 in
         let fn i (s,(_,p)) =
           if i = 0 then pr "if (%s\n" s
           else if i = last then pr "} else {%s\n" (if s = "" then s else " " ^ s)
           else pr "} else if (%s\n" s;
           p ()
         in
         List.iteri fn l; pr "}\n"
      | Some e ->
         pr "%s\n" e;
         let fn (s,(_,p)) =
           pr "%s\n" s; p ();
           if not final then pr "break;\n";
           pr "}\n"
         in
         List.iter fn l; pr "}\n"
    in
    (live, print)

  and seq reserved i c emit =
    let simple x args fn =
      let (l, p) = emit reserved c in
      (ops args (S.remove x l), fun () -> pr "val %s = %s;\n" x (fn ()); p ())
    in
    match i with
    | Move(x,o)   -> simple x [o] (fun () -> print_op o)
    | Load(x,o,i) -> simple x [o] (fun () -> Printf.sprintf "F(%s)[%d]" (print_op o) i)
    | Dyn(x,o,i)  ->
       simple x [o] (fun () -> Printf.sprintf "FIELD(%s, %d)" (print_op o) i)
    | Value(x,o)  -> simple x [o] (fun () -> Printf.sprintf "result(%s)" (print_op o))
    | Arg(x,o)    -> simple x [o] (fun () -> Printf.sprintf "ARG(%s)" (print_op o))
    | Store(x,i,o) ->
       let (l, p) = emit reserved c in
       (ops [Loc x; o] l, fun () -> pr "F(%s)[%d] = %s;\n" x i (print_op o); p ())
    | Print s     ->
       let (l, p) = emit false c in
       (l, fun () -> pr "fputs(%s, stdout);\n" (quote s); p ())
    | Lazy(x,o)   ->
       let (l, p) = emit false c in
       (ops [Loc x; o] l, fun () -> pr "set_lazy(%s, %s);\n" x (print_op o); p ())
    | Start x     ->
       let (l, p) = emit reserved c in
       (S.add x l, fun () -> pr "start_lazy(%s);\n" x; p ())
    | Spawn x     ->
       let (l, p) = emit reserved c in
       (S.add x l, fun () -> pr "spawn(%s);\n" x; p ())
    | Call(r,cl)  ->
       let (l, p) = emit false c in
       let l = match r with None -> l | Some x -> S.remove x l in
       let print top =
         (match r with None -> () | Some x -> pr "val %s = " x);
         pr "%s;%s\n" (call cl top) cl.pos
       in
       (ops cl.args l,
        fun () -> if may_alloc allocates cl then keep l print else print top; p ())
    | Alloc(x,n,kind,fs,pos) ->
       let (l, p) = emit true c in
       let l = ops (List.map snd fs) (S.remove x l) in
       let print () =
         if not reserved then
           begin
             let size = n + 1 + run c in
             pr "if (FULL(%d)) {\n" size;
             keep l (fun top -> pr "pml_gc(%s, %d * sizeof(val));\n" top size);
             pr "}\n"
           end;
         pr "val %s = alloc(%d, %s);%s\n" x n kind pos;
         List.iter (fun (i,o) -> pr "F(%s)[%d] = %s;\n" x i (print_op o)) fs;
         p ()
       in
       (l, print)
  in
  let (_, p) = emit false S.empty c in
  p ()

(** {5 Production of LLVM} *)

module M = Map.Make(String)

(** Values are pointers in the address space 1: LLVM knows that the GC may change
    them during a call. A function that may allocate has the allocation pointer as first
    argument, and gives it back with its result. *)
let gc = "ptr addrspace(1)"

(** What comes before the program: the functions with a frame that the GC must read, or
    that are called by the C code. *)
let prelude = {llvm|
attributes #0 = { nounwind }
!0 = !{!"branch_weights", i32 1, i32 1000000} ; for the calls of the GC
!1 = !{!"branch_weights", i32 16, i32 1}
!2 = !{!"branch_weights", i32 1, i32 16}
attributes #1 = { nounwind "gc-leaf-function" }
declare ptr @llvm.frameaddress.p0(i32)
declare ptr @pml_collect(ptr, i64)
declare i32 @pml_full(ptr, i64)
declare void @pml_print(ptr)
declare void @pml_abort(ptr)
declare void @pml_restore(ptr, ptr, ptr)
declare i32 @pml_is_done(ptr)
declare ptr @pml_result(ptr)
declare void @pml_start_lazy(ptr)
declare void @pml_set_lazy(ptr, ptr)
declare void @pml_spawn(ptr)
declare i32 @pml_take_task(ptr)
declare ptr @pml_global(ptr)
declare void @pml_add_static(ptr)
declare ptr @pml_arg(i64)
declare ptr @pml_enter(ptr)
declare void @pml_leave(ptr)
declare void @pml_set_root(ptr)
declare ptr @pml_get_root()
declare { ptr, ptr } @pml_capture(ptr)
declare ptr @pml_restored()
declare { ptr, ptr } @pml_wait(ptr)

; The GC only updates the values in the address space 1, which are not in a structure.
; The conversions and the results of functions use an empty assembly instruction, that
; LLVM cannot move after a call, nor remove when the same one was done before a call.
define internal ptr @raw(ptr addrspace(1) %v) alwaysinline #1 {
  %r = call ptr asm sideeffect "", "=r,0"(ptr addrspace(1) %v) #1
  ret ptr %r
}
define internal ptr addrspace(1) @val(ptr %p) alwaysinline #1 {
  %v = call ptr addrspace(1) asm sideeffect "", "=r,0"(ptr %p) #1
  ret ptr addrspace(1) %v
}
define internal ptr addrspace(1) @here(ptr addrspace(1) %v) alwaysinline #1 {
  %r = call ptr addrspace(1) asm sideeffect "", "=r,0"(ptr addrspace(1) %v) #1
  ret ptr addrspace(1) %r
}

define internal { ptr, ptr addrspace(1) } @pml_delim(ptr %hp, ptr addrspace(1) %env, ptr addrspace(1), ptr addrspace(1), ptr addrspace(1), ptr addrspace(1)) noinline #0 gc "statepoint-example" {
  %f = load ptr, ptr addrspace(1) %env
  %here = call ptr @llvm.frameaddress.p0(i32 0)
  %old = call ptr @pml_enter(ptr %here) #1
  %r = call { ptr, ptr addrspace(1) } %f(ptr %hp, ptr addrspace(1) null, ptr addrspace(1) %env, ptr addrspace(1) undef, ptr addrspace(1) undef, ptr addrspace(1) undef)
  call void @pml_leave(ptr %old) #1
  ret { ptr, ptr addrspace(1) } %r
}

; [pml_capture] returns once with the continuation, and then without it each time it is
; used. The closure is not in the frame, because the continuation would keep it.
define internal { ptr, ptr addrspace(1) } @pml_save(ptr %hp, ptr addrspace(1) %env, ptr addrspace(1), ptr addrspace(1), ptr addrspace(1), ptr addrspace(1)) noinline #0 gc "statepoint-example" {
  %e = call ptr @raw(ptr addrspace(1) %env) #1
  call void @pml_set_root(ptr %e) #1
  %c = call { ptr, ptr } @pml_capture(ptr %hp)
  %hp1 = extractvalue { ptr, ptr } %c, 0
  %k = extractvalue { ptr, ptr } %c, 1
  %again = icmp eq ptr %k, null
  br i1 %again, label %resume, label %first
first:
  %e1 = call ptr @pml_get_root() #1
  %env1 = call ptr addrspace(1) @val(ptr %e1) #1
  %k1 = call ptr addrspace(1) @val(ptr %k) #1
  %f = load ptr, ptr addrspace(1) %env1
  %r = musttail call { ptr, ptr addrspace(1) } %f(ptr %hp1, ptr addrspace(1) %k1, ptr addrspace(1) %env1, ptr addrspace(1) undef, ptr addrspace(1) undef, ptr addrspace(1) undef)
  ret { ptr, ptr addrspace(1) } %r
resume:
  %v = call ptr @pml_restored() #1
  %v1 = call ptr addrspace(1) @val(ptr %v) #1
  %r0 = insertvalue { ptr, ptr addrspace(1) } undef, ptr %hp1, 0
  %r1 = insertvalue { ptr, ptr addrspace(1) } %r0, ptr addrspace(1) %v1, 1
  ret { ptr, ptr addrspace(1) } %r1
}

define internal { ptr, ptr addrspace(1) } @pml_wait_task(ptr %hp, ptr addrspace(1) %v, ptr addrspace(1), ptr addrspace(1), ptr addrspace(1), ptr addrspace(1)) noinline #0 gc "statepoint-example" {
  %e = call ptr @raw(ptr addrspace(1) %v) #1
  call void @pml_set_root(ptr %e) #1
  %c = call { ptr, ptr } @pml_wait(ptr %hp)
  %hp1 = extractvalue { ptr, ptr } %c, 0
  %r = extractvalue { ptr, ptr } %c, 1
  %r1 = call ptr addrspace(1) @val(ptr %r) #1
  %r2 = insertvalue { ptr, ptr addrspace(1) } undef, ptr %hp1, 0
  %r3 = insertvalue { ptr, ptr addrspace(1) } %r2, ptr addrspace(1) %r1, 1
  ret { ptr, ptr addrspace(1) } %r3
}

; A task, computed by another thread.
define ptr @pml_run(ptr %hp, ptr %f, ptr %v) noinline #0 gc "statepoint-example" {
  %v1 = call ptr addrspace(1) @val(ptr %v) #1
  %r = call { ptr, ptr addrspace(1) } %f(ptr %hp, ptr addrspace(1) null, ptr addrspace(1) %v1, ptr addrspace(1) undef, ptr addrspace(1) undef, ptr addrspace(1) undef)
  %hp1 = extractvalue { ptr, ptr addrspace(1) } %r, 0
  ret ptr %hp1
}
|llvm}

(** All the functions have the same number of parameters, which are in registers: this is
    what LLVM needs for [musttail]. The other arguments are written in an array, and read
    at the beginning of the function. *)
let in_registers = 5

let split_args l =
  assert (List.length l <= 1024);          (* MAX_ARGS in runtime.c *)
  let l = List.mapi (fun i x -> (i - in_registers, x)) l in
  let (l1, l2) = List.partition (fun (i,_) -> i < 0) l in
  (List.map snd l1, l2)

let arg_slot b i =
  let x = Printf.sprintf "%%a.%d" (new_id ()) in
  Printf.bprintf b "  %s = call ptr @pml_arg(i64 %d) #1\n" x i; x

(** Print what is before a call, and return the arguments with their types. *)
let pass_args b values =
  let (l1, l2) = split_args values in
  let fn (i,v) = Printf.bprintf b "  store %s %s, ptr %s\n" gc v (arg_slot b i) in
  List.iter fn l2;
  let missing = List.init (in_registers - List.length l1) (fun _ -> "undef") in
  List.map (fun v -> gc ^ " " ^ v) (l1 @ missing)

(** The parameters with their types. The function prints the beginning of the body. *)
let get_args b names =
  let (l1, l2) = split_args names in
  let fn (i,x) =
    let p = arg_slot b i in
    Printf.bprintf b "  %%%s = load %s, ptr %s\n" x gc p
  in
  let missing = List.init (in_registers - List.length l1) (fun _ -> "") in
  let l1 = List.map (fun x -> " %" ^ x) l1 @ missing in
  (List.map (fun x -> gc ^ x) l1, fun () -> List.iter fn l2)

type join = { label : string; mutable from : (string * string * string) list }

let word n kind =
  let k = match kind with
    | "VALUES" -> 0
    | "SKIP"   -> 8
    | "STATIC" -> 24
    | "LAZY"   -> 32
    | _        -> assert false
  in
  (n lsl 6) lor k lor 1

(** Constants, except the global variables. *)
let llvm_const c = match c with
  | CUnit      -> "null"
  | CAtom n    -> Printf.sprintf "inttoptr (i64 %d to %s)" (2 * n + 1) gc
  | CHead(n,s) -> Printf.sprintf "inttoptr (i64 %d to %s)" ((n lsl 16) lor s) gc
  | CClos f    ->
     Printf.sprintf "addrspacecast (ptr getelementptr (i8, ptr @%s_clos, i64 8) to %s)" f gc
  | CCode f    -> Printf.sprintf "addrspacecast (ptr @%s to %s)" f gc
  | CGlob _    -> assert false

(** Option of the compilers. *)
let level = ref "-O2"

(** Number of recursive calls which are not tail calls, and number of instructions. *)
let rec recursive_calls : string -> code -> int * int = fun f c ->
  let sum l = List.fold_left (fun (a,b) (c,d) -> (a + c, b + d)) (0, 1) l in
  match c with
  | Seq(Call(_,{fn = Direct g; _}),c) when g = f -> sum [(1, 0); recursive_calls f c]
  | Seq(_,c)                                     -> sum [recursive_calls f c]
  | Join(_,c,d)                                  -> sum (List.map (recursive_calls f) [c; d])
  | c -> sum (List.map (recursive_calls f) (branches c))

(** Greatest number of recursive calls during one execution of the code. *)
let rec depth_calls : string -> code -> int = fun f c ->
  let max l = List.fold_left max 0 (List.map (depth_calls f) l) in
  match c with
  | Tail {fn = Direct g; _} when g = f           -> 1
  | Seq(Call(_,{fn = Direct g; _}),c) when g = f -> 1 + depth_calls f c
  | Seq(_,c)                                     -> depth_calls f c
  | Join(_,c,d)                                  -> depth_calls f c + depth_calls f d
  | c                                            -> max (branches c)

(** LLVM never inlines a function in itself. So we give it copies: the function calls
    the first one, which calls the second one, etc., and the last one calls the
    function. *)
let copies : c_fun -> int = fun f ->
  if !level = "-O0" || !level = "-O1" then 0 else
  match recursive_calls f.name f.code with
  | (1, n) when n <= 100 -> 3
  | (2, n) when n <= 100 -> 2
  | _                    -> 0

(** Print a function, or a copy of it, called [name]. The recursive calls which are not tail
    calls use the function [next]. *)
let print_llvm :
      (string -> bool) -> (string -> bool) -> (string -> string) -> Buffer.t -> c_fun ->
      string -> string -> unit =
  fun allocates has_hp str b f name next ->
  let pr fmt = Printf.bprintf b fmt in
  let fresh x = Printf.sprintf "%s.%d" x (new_id ()) in
  let label () = fresh "L" in
  let block = ref "entry" in
  let start l = pr "%s:\n" l; block := l in
  let set fmt =
    let x = fresh "%v" in
    Printf.ksprintf (fun s -> pr "  %s = %s\n" x s; x) fmt
  in
  let value env o = match o with
    | Loc x              -> (try M.find x env with Not_found -> assert false)
    | Cst (CGlob(f,x))   -> set "load %s, ptr @%s.%s" gc f x
    | Cst c              -> llvm_const c
  in
  (* for the functions written in C *)
  let raw v = set "call ptr @raw(%s %s) #1" gc v in
  let of_raw p = set "call %s @val(ptr %s) #1" gc p in
  let field v i = set "getelementptr ptr, %s %s, i64 %s" gc v i in
  let load v i = set "load %s, %s %s" gc gc (field v (string_of_int i)) in
  let header v = set "load i64, %s %s" gc v in
  let int v = set "ptrtoint %s %s to i64" gc v in
  let atomic v = set "trunc i64 %s to i1" (int v) in
  let own = has_hp f.name in
  let ret hp v =
    if own then
      let r = set "insertvalue { ptr, ptr addrspace(1) } undef, ptr %s, 0" hp in
      pr "  ret { ptr, ptr addrspace(1) } %s\n" (set "insertvalue { ptr, ptr addrspace(1) } %s, %s %s, 1" r gc v)
    else pr "  ret %s %s\n" gc v
  in
  let phi ty l = 
    set "phi %s %s" ty
      (String.concat ", " (List.map (fun (v,l) -> Printf.sprintf "[%s, %%%s]" v l) l))
  in
  (* Test with a value for each case *)
  let choose ?(prof="") c ty yes no =
    let (l1, l2, l3) = (label (), label (), label ()) in
    pr "  br i1 %s, label %%%s, label %%%s%s\n" c l1 l2 prof;
    start l1; let v1 = yes () in let b1 = !block in pr "  br label %%%s\n" l3;
    start l2; let v2 = no () in let b2 = !block in pr "  br label %%%s\n" l3;
    start l3; phi ty [(v1,b1); (v2,b2)]
  in
  let blocks_index v = set "ashr i64 %s, 16" (header v) in
  let atoms_index v = set "ashr i64 %s, 1" (int v) in
  let tag env t o =
    let v = value env o in
    match t with
    | Atoms_tag  -> atoms_index v
    | Blocks_tag -> blocks_index v
    | Any_tag    ->
       choose (atomic v) "i64" (fun () -> atoms_index v) (fun () -> blocks_index v)
    | Same_tag n ->
       let i = atoms_index v in
       set "select i1 %s, i64 %s, i64 %d" (atomic v) i n
  in
  let test env t = match t with
    | Atomic o       -> atomic (value env o)
    | Block o        -> set "xor i1 %s, true" (atomic (value env o))
    | Has_tag(t,o,n,m) ->
       (* a bit is enough, and LLVM knows how to simplify this test *)
       let rec bit i = if (n lxor m) lsr i land 1 = 1 then i else bit (i + 1) in
       let i = bit 0 in
       let b = set "trunc i64 %s to i1" (set "lshr i64 %s, %d" (tag env t o) i) in
       if n lsr i land 1 = 1 then b else set "xor i1 %s, true" b
    | Done o         ->
       set "icmp ne i32 %s, 0"
         (set "call i32 @pml_is_done(ptr %s) #1" (raw (value env o)))
    | Taken o        ->
       set "icmp eq i32 %s, 0"
         (set "call i32 @pml_take_task(ptr %s) #1" (raw (value env o)))
  in
  (* The function and its arguments, and whether it takes the allocation pointer. *)
  let call self env hp c =
    (* the closure given to [save] or [delim] contains the address of its code *)
    let args = match (c.fn, c.args) with
      | (Runtime _, Cst (CCode _)::l) -> l
      | (_, l)                        -> l
    in
    let args = pass_args b (List.map (value env) args) in
    let (fn, takes) = match c.fn with
      | Direct g  -> ("@" ^ (if g = f.name then self else g), has_hp g)
      | Runtime f -> ("@pml_" ^ f, true)
      | Closure o -> (set "load ptr, %s %s" gc (value env o), true)
    in
    let args = if takes then ("ptr " ^ hp) :: args else args in
    let args = String.concat ", " args in
    (Printf.sprintf "%s %s(%s) #%d" (if takes then "{ ptr, ptr addrspace(1) }" else gc) fn args
       (match c.alloc with `Fun f when not (allocates f) -> 1 | _ -> 0), takes)
  in
  let result env hp c =
    let (c, takes) = call next env hp c in
    let r = set "call %s" c in
    if takes then
      let hp' = set "extractvalue { ptr, ptr addrspace(1) } %s, 0" r in
      let v = set "extractvalue { ptr, ptr addrspace(1) } %s, 1" r in
      ((if own then hp' else hp), set "call %s @here(%s %s) #1" gc gc v)
    else (hp, r)
  in
  let rec emit env hp reserved join c = match c with
    | Ret o              -> ret hp (value env o)
    | Yield o            ->
       let v = value env o in
       let j = match join with Some j -> j | None -> assert false in
       j.from <- (v, hp, !block) :: j.from;
       pr "  br label %%%s\n" j.label
    | Tail c             ->
       let takes = match c.fn with Direct f -> has_hp f | _ -> true in
       if takes = own then
         let (c, _) = call f.name env hp c in
         let r = set "musttail call %s" c in
         pr "  ret %s %s\n" (if own then "{ ptr, ptr addrspace(1) }" else gc) r
       else
         let (hp, v) = result env hp c in ret hp v
    | Join(x,c,d)        ->
       let j = { label = label (); from = [] } in
       emit env hp false (Some j) c;
       if j.from <> [] then
         begin
           start j.label;
           let v = phi gc (List.map (fun (v,_,l) -> (v,l)) j.from) in
           let hp =
             if own then phi "ptr" (List.map (fun (_,h,l) -> (h,l)) j.from) else hp in
           emit (M.add x v env) hp false join d
         end
    | If(l,_,d)          ->
       (* The branch with a recursive call is more likely, because the other one is only
          used once at the end. This is false if there are several calls: a binary tree
          has as many leaves as nodes. *)
       let calls c = depth_calls f.name c in
       let prof c = match (l, calls c, calls d) with
         | ([_], 1, 0) -> ", !prof !1"
         | ([_], 0, 1) -> ", !prof !2"
         | _           -> ""
       in
       let fn (t,_,c) =
         let t = test env t in
         let (l1, l2) = (label (), label ()) in
         pr "  br i1 %s, label %%%s, label %%%s%s\n" t l1 l2 (prof c);
         start l1; emit env hp false join c;
         start l2
       in
       List.iter fn l; emit env hp false join d
    | Switch(t,o,_,l)    ->
       let i = tag env t o in
       let l = List.map (fun (n,_,c) -> (n, label (), c)) l in
       let (cases, (_,default,_)) = match List.rev l with
         | d::l -> (List.rev l, d)
         | []   -> assert false
       in
       pr "  switch i64 %s, label %%%s [%s]\n" i default
         (String.concat " "
            (List.map (fun (n,l,_) -> Printf.sprintf "i64 %d, label %%%s" n l) cases));
       List.iter (fun (_,l,c) -> start l; emit env hp false join c) l
    | Abort s            ->
       pr "  call void @pml_abort(ptr %s) #1\n  unreachable\n" (str s)
    | Throw(k,o)         ->
       let k = raw (value env (Loc k)) in
       pr "  call void @pml_restore(ptr %s, ptr %s, ptr %s)\n  unreachable\n" hp k
         (raw (value env o))
    | Seq(i,c)           ->
       let next ?(hp=hp) ?(reserved=reserved) env = emit env hp reserved join c in
       let bind ?hp ?reserved x v = next ?hp ?reserved (M.add x v env) in
       match i with
       | Move(x,o)    -> bind x (value env o)
       | Load(x,o,i)  -> bind x (load (value env o) i)
       | Dyn(x,o,i)   ->
          let v = value env o in
          let size = set "and i64 %s, 65535" (header v) in
          let i = set "urem i64 %d, %s" i size in
          bind x (set "load %s, %s %s" gc gc (field v (set "add i64 %s, 1" i)))
       | Arg(x,o)     ->
          let v = value env o in
          bind x (choose (atomic v) gc (fun () -> "null") (fun () -> load v 1))
       | Store(x,i,o) ->
          let v = value env o in
          let p = field (value env (Loc x)) (string_of_int i) in
          pr "  store %s %s, %s %s\n" gc v gc p; next env
       | Print s      ->
          pr "  call void @pml_print(ptr %s) #1\n" (str s); next ~reserved:false env
       | Lazy(x,o)    ->
          let r = raw (value env o) in
          pr "  call void @pml_set_lazy(ptr %s, ptr %s) #1\n"
            (raw (value env (Loc x))) r;
          next ~reserved:false env
       | Value(x,o)   ->
          bind x (of_raw (set "call ptr @pml_result(ptr %s) #1" (raw (value env o))))
       | Start x      ->
          pr "  call void @pml_start_lazy(ptr %s) #1\n" (raw (value env (Loc x)));
          next env
       | Spawn x      ->
          pr "  call void @pml_spawn(ptr %s) #1\n" (raw (value env (Loc x))); next env
       | Call(x,cl)   ->
          let (hp, v) = result env hp cl in
          let env = match x with Some x -> M.add x v env | None -> env in
          next ~hp ~reserved:false env
       | Alloc(x,n,kind,fs,_) ->
          let hp =
            if reserved then hp else
              let size = 8 * (n + 1 + run c) in
              let full =
                set "icmp ne i32 %s, 0"
                  (set "call i32 @pml_full(ptr %s, i64 %d) #1" hp size) in
              choose ~prof:", !prof !0" full "ptr"
                (fun () -> set "call ptr @pml_collect(ptr %s, i64 %d)" hp size)
                (fun () -> hp)
          in
          let fs = List.map (fun (i,o) -> (i, value env o)) fs in
          pr "  store i64 %d, ptr %s\n" (word n kind) hp;
          let p = set "getelementptr ptr, ptr %s, i64 1" hp in
          List.iter (fun (i,v) ->
            pr "  store %s %s, ptr %s\n" gc v
              (set "getelementptr ptr, ptr %s, i64 %d" p i)) fs;
          let hp = set "getelementptr ptr, ptr %s, i64 %d" hp (n + 1) in
          bind ~hp ~reserved:true x (of_raw p)
  in
  let ps = f.params @ (if f.env then ["env"] else []) in
  let (args, start) = get_args b ps in
  let args = if own then "ptr %hp" :: args else args in
  pr "; %s\ndefine internal %s @%s(%s) %s#%d gc \"statepoint-example\" {\nentry:\n"
    f.where (if own then "{ ptr, ptr addrspace(1) }" else gc) name (String.concat ", " args)
    (if name = f.name then "" else "alwaysinline ") (if allocates f.name then 0 else 1);
  start ();
  let env = List.fold_left (fun env x -> M.add x ("%" ^ x) env) M.empty ps in
  emit env (if own then "%hp" else "null") false None (sink allocates f.code);
  pr "}\n\n"

(** Print the whole program: functions, and definitions of the global variables in their
    order. *)
let llvm_program allocates has_hp is_used parallel funs main ch =
  let b = Buffer.create 100000 in
  let data = Buffer.create 10000 in
  let pr fmt = Printf.bprintf b fmt in
  let str s =
    let name = Printf.sprintf "@str.%d" (new_id ()) in
    let c = Buffer.create 100 in
    String.iter (fun x -> Printf.bprintf c "\\%02X" (Char.code x)) s;
    Printf.bprintf data "%s = private constant [%d x i8] c\"%s\\00\"\n" name
      (String.length s + 1) (Buffer.contents c);
    name
  in
  let print f =
    let n = copies f in
    let name i = if i = 0 || i > n then f.name else Printf.sprintf "%s.copy%d" f.name i in
    for i = 0 to n do print_llvm allocates has_hp str b f (name i) (name (i + 1)) done;
    if is_used f then
      let code =
        if f.env then f.name else
          begin
            let list l = String.concat ", " l in
            let (args, start) = get_args b (f.params @ ["env"]) in
            pr "define internal { ptr, ptr addrspace(1) } @%s_env(%s) #%d gc \"statepoint-example\" {\n"
              f.name (list ("ptr %hp" :: args))
              (if allocates f.name then 0 else 1);
            start ();
            let args = pass_args b (List.map ((^) "%") f.params) in
            if has_hp f.name then
              pr "  %%r = musttail call { ptr, ptr addrspace(1) } @%s(%s)\n  ret { ptr, ptr addrspace(1) } %%r\n}\n\n" f.name
                (list ("ptr %hp" :: args))
            else
              begin
                pr "  %%v = call %s @%s(%s) #1\n" gc f.name (list args);
                pr "  %%r = insertvalue { ptr, ptr addrspace(1) } undef, ptr %%hp, 0\n";
                pr "  %%s = insertvalue { ptr, ptr addrspace(1) } %%r, %s %%v, 1\n  ret { ptr, ptr addrspace(1) } %%s\n}\n\n" gc
              end;
            f.name ^ "_env"
          end
      in
      let n = if f.lazy_ <> NoLz then 3 else 1 in
      let slots = if n = 3 then ", ptr null, ptr null" else "" in
      Printf.bprintf data "@%s_clos = internal global { i64, ptr%s } { i64 %d, ptr @%s%s }\n"
        f.name (if n = 3 then ", ptr, ptr" else "") (word n "STATIC") code slots
  in
  List.iter print funs;
  let global e = match e with
    | CGlob(f,x) -> Printf.sprintf "@%s.%s" f x
    | _          -> assert false
  in
  pr "define void @pml_main(ptr %%hp0) noinline #0 gc \"statepoint-example\" {\n";
  let hp = ref "%hp0" in
  let none = String.concat ", " (pass_args b []) in
  let fn d = match d with
    | `File _       -> ()
    | `Def(e, name) ->
       let i = new_id () in
       let g = global e in
       Printf.bprintf data "%s = internal global %s null\n" g gc;
       pr "  call void @pml_add_static(ptr %s) #1\n" g;
       if has_hp name then
         begin
           pr "  %%r.%d = call { ptr, ptr addrspace(1) } @%s(ptr %s, %s)\n" i name !hp
             none;
           pr "  %%v.%d = extractvalue { ptr, ptr addrspace(1) } %%r.%d, 1\n" i i;
           pr "  %%hp.%d = extractvalue { ptr, ptr addrspace(1) } %%r.%d, 0\n" i i;
           hp := Printf.sprintf "%%hp.%d" i
         end
       else pr "  %%v.%d = call %s @%s(%s) #1\n" i gc name none;
       pr "  %%p.%d = call ptr @raw(%s %%v.%d) #1\n" i gc i;
       pr "  %%q.%d = call ptr @pml_global(ptr %%p.%d) #1\n" i i;
       pr "  %%w.%d = call %s @val(ptr %%q.%d) #1\n" i gc i;
       pr "  store %s %%w.%d, ptr %s\n" gc i g
  in
  List.iter fn main;
  pr "  ret void\n}\n";
  Printf.fprintf ch "; %s\n" (if parallel then "PARALLEL" else "");
  output_string ch prelude;
  Buffer.output_buffer ch data; output_char ch '\n';
  Buffer.output_buffer ch b

(** {5 From terms to low level code} *)

(** What to do with the result of a term. *)
type cont =
  | Return
  | Result                                 (** of a [Join] *)
  | Bind of string option * (op -> code)   (** possible name of the variable *)

let print : bool -> info -> out_channel -> unit = fun llvm info ch ->
  let files = files info in
  List.iter (fun (_,defs) ->
    List.iter (fun g -> g.gconst <- find_const g.gterm) defs) files;
  let used = used_vars files in
  let { arity; known } = calls info in
  let temp () = Printf.sprintf "t_%d" (new_id ()) in
  let constrs = constrs info in
  let headed = headers info constrs in
  let file = ref "" in
  (* Comment with the position of a node. *)
  let at k = match k with
    | Flow.(Lam l | App(l,_) | Rec l | Prj(l,_) | Con(l,_) | Cas l) ->
       let (n,_,_) = l in
       if n = "" then "" else
         let (fn, pos) = position l in
         if fn = !file then Printf.sprintf " /* %s */" pos
         else Printf.sprintf " /* %s:%s */" fn pos
    | _ -> ""
  in
  (* functions already translated, and constant closures that are used *)
  let done_ = Hashtbl.create 101 in
  let funs = ref [] in
  let closures = Hashtbl.create 101 in
  (* true if there is a block in scope whose fields are not known yet *)
  let filling = ref false in
  let const c = Hashtbl.replace closures c (); Cst c in
  (* Is the closure useless for a direct call ? *)
  let direct l = l.laz = NoLz && closed l in
  let return k o = match k with
    | Return    -> Ret o
    | Result    -> Yield o
    | Bind(_,f) -> f o
  in
  let name k = match k with Bind(Some x,_) -> x | _ -> temp () in
  let rec valu ?x v (k : op -> code) : code =
    let x () = match x with Some x -> x | None -> temp () in
    match v with
    | Var y           ->
       k (match y.const with Some c -> const c | None -> Loc (vname y))
    | Glob g          -> k (const (glob_expr g))
    | Unit            -> k (Cst CUnit)
    | Con(_,n,None)   -> k (Cst (CAtom n))
    | Con(c,n,Some v) ->
       let start = if constrs.tagged c then 1 else 0 in
       let (start, size, fs) = match (v, c) with
         | (Rec(r,fs), Flow.Con(_,s)) when constrs.merged c s ->
            let start = if headed r then 1 else 0 in
            (start, Hashtbl.find info.layout.sizes r, fs)
         | _                                 -> (start, 1, [(0,v)])
       in
       block (x ()) (at c) start n size fs k
    | Rec(r,fs)       ->
       let size = Hashtbl.find info.layout.sizes r in
       block (x ()) (at r) (if headed r then 1 else 0) 0 size fs k
    | Lam l           -> closure (x ()) (arity l.node) l k

  (* The fields are computed before the allocation, except in [fix]. *)
  and block x pos start index size fs k =
    values (List.map snd fs) (fun os ->
      let fs = List.map2 (fun (i,_) o -> (start + i, o)) fs os in
      let fs = header start index size @ holes start size fs in
      Seq(Alloc(x, start + size, kind start, fs, pos), k (Loc x)))

  and kind start = if start = 0 then "VALUES" else "SKIP"

  and header start index size =
    if start = 0 then [] else [(0, Cst (CHead(index, size)))]

  and holes start size fs =
    let fn i = not (List.mem_assoc (start + i) fs) in
    let hs = List.filter fn (List.init size (fun i -> i)) in
    fs @ List.map (fun i -> (start + i, Cst CUnit)) hs

  and values vs k = match vs with
    | []    -> k []
    | v::vs -> valu v (fun o -> values vs (fun os -> k (o::os)))

  and closure x n l k =
    func n l;
    if closed l then k (const (clos_expr l)) else
      let fvs = List.map (fun y -> Loc (vname y)) (fvs_lam l []) in
      let slots = if l.laz <> NoLz then [Cst CUnit; Cst CUnit] else [] in
      let fs = Cst (CCode (code_name l)) :: slots @ fvs in
      let fs = List.mapi (fun i o -> (i,o)) fs in
      let c = k (Loc x) in
      let c = if l.laz = Parallel && not !filling then Seq(Spawn x, c) else c in
      Seq(Alloc(x, List.length fs, (if l.laz = NoLz then "SKIP" else "LAZY"), fs, at l.node), c)

  (* C function for a function with [n] arguments. *)
  and func n l =
    if not (Hashtbl.mem done_ l.arg.id) then
      begin
        Hashtbl.add done_ l.arg.id ();
        let rec args n l acc = match (n, l.body) with
          | (1, t)            -> (List.rev (l.arg::acc), t)
          | (_, Valu(Lam l')) -> args (n-1) l' (l.arg::acc)
          | _                 -> assert false
        in
        let (xs, t) = args n l [] in
        let save = !file in
        let where = match l.node with
          | Flow.Lam p when p <> ("",0,0) ->
             let (fn, pos) = position p in
             file := fn;
             Printf.sprintf "%s, %s:%s" l.fun_name fn pos
          | _                             -> l.fun_name
        in
        let start = if l.laz <> NoLz then 3 else 1 in
        let body =
          if l.laz = NoLz then term Return t else
            Seq(Start "env",
            Join("r", term Result t, Seq(Lazy("env", Loc "r"), Ret (Loc "r"))))
        in
        let fn (i, c) y = (i+1, Seq(Load(vname y, Loc "env", i), c)) in
        let (_, code) = List.fold_left fn (start, body) (fvs_lam l []) in
        let code =
          let get = let x = temp () in Seq(Value(x, Loc "env"), Ret (Loc x)) in
          let done_ = (Done (Loc "env"), "", get) in
          match l.laz with
          | NoLz     -> code
          | Lazy     -> If([done_], "", code)
          | Parallel ->
             let wait =
               { fn = Runtime "wait_task"; args = [Loc "env"]; alloc = `Yes; pos = "" } in
             If([done_; (Taken (Loc "env"), "", Tail wait)], "", code)
        in
        file := save;
        let closed = if closed l then Some (clos_expr l) else None in
        funs := { name = code_name l; params = List.map vname xs; where; code
                ; env = not (direct l); closed; lazy_ = l.laz } :: !funs
      end

  (* The C function with the closure as argument. *)
  and fun_name l =
    if direct l then (ignore (const (clos_expr l)); code_name l ^ "_env")
    else code_name l

  and term k t : code = match t with
    | Valu v       -> (match k with
                       | Bind(Some x,_) -> valu ~x v (return k)
                       | _              -> valu v (return k))
    | Fix(x,v)     -> fix k x v
    | Appl(t,args) -> apply k t args
    | Let(y,t,u)   ->
       let u () = term k u in
       if y.const <> None then (constant t; u ())
       else if used y then
         let x = vname y in
         let fn o = if o = Loc x then u () else Seq(Move(x,o), u ()) in
         term (Bind(Some x, fn)) t
       else term (Bind(None, fun _ -> u ())) t
    | Save l       -> closure (temp ()) 1 l (fun o -> call k "save" l o)
    | Delm l       -> closure (temp ()) 1 l (fun o -> call k "delim" l o)
    | Rest(x,t)    -> term (Bind(None, fun o -> Throw(vname x, o))) t
    | Proj(p,v,l)  ->
       valu v (fun o ->
         let start = if headed p then 1 else 0 in
         let x = name k in
         match Hashtbl.find_opt info.layout.projs p with
         | Some (Some i) -> Seq(Load(x, o, start + i), return k (Loc x))
         | Some None     ->
            let i = Layout.M.find l info.layout.labels in
            Seq(Dyn(x, o, i), return k (Loc x))
         | None          -> Abort "unknown record")
    | Case(c,v,bs) -> valu v (fun o -> case k c o bs)
    | Prnt s       -> Seq(Print s, return k (Cst CUnit))
    | Fail s       -> Abort s

  and call k fn l o =
    let c = { fn = Runtime fn; args = [Cst (CCode (fun_name l)); o]; alloc = `Yes; pos = "" } in
    result k c

  and result k c = match k with
    | Return    -> Tail c
    | Result
    | Bind _    -> let x = name k in Seq(Call(Some x, c), return k (Loc x))

  (* The value of a constant is already known, but not the code of functions. *)
  and constant t = match t with
    | Valu(Lam l)
    | Fix(_,Lam l) -> func (arity l.node) l
    | _            -> ()

  and fix k x v = match v with
    | _ when x.const <> None -> constant (Fix(x,v)); valu (Var x) (return k)
    | Lam _                  -> valu ~x:(vname x) v (return k)
    | Con _ | Rec _          -> fix_block k (vname x) v
    | _                      -> valu v (return k)

  (* The block is allocated first, because the fields contain its address. There is
     no call before the end. *)
  and fix_block k x v =
    let start_of v = match v with
      | Con(c,_,_) -> if constrs.tagged c then 1 else 0
      | Rec(r,_)   -> if headed r then 1 else 0
      | _          -> 0
    in
    let (start, index, size, fs, pos) = match v with
      | Con(c,n,Some (Rec(r,fs) as w))
           when constrs.merged c (match c with Flow.Con(_,s) -> s | _ -> "") ->
         (start_of w, n, Hashtbl.find info.layout.sizes r, fs, at c)
      | Con(c,n,Some w)  -> (start_of v, n, 1, [(0,w)], at c)
      | Rec(r,fs)        -> (start_of v, 0, Hashtbl.find info.layout.sizes r, fs, at r)
      | _                -> (0, 0, 0, [], "")
    in
    if size = 0 then valu v (return k) else
    let rec fill fs = match fs with
      | []        -> filling := false; return k (Loc x)
      | (i,v)::fs -> filling := true; valu v (fun o -> Seq(Store(x, start + i, o), fill fs))
    in
    let init = header start index size @ holes start size [] in
    Seq(Alloc(x, start + size, kind start, init, pos), fill fs)

  (* The arguments are evaluated from right to left, then the function. *)
  and apply k t args =
    let rec eval args acc k = match args with
      | []        -> k acc
      | (n,u)::l  -> term (Bind(None, fun o -> eval l ((n,o)::acc) k)) u
    in
    let rec fn (head : (op -> code) -> code) t args =
      let (n,_) = List.hd args in
      match arity n with
      | exception Not_found -> Abort "unknown function"
      | n'                  ->
      let now = List.filteri (fun i _ -> i < n') args in
      let later = List.filteri (fun i _ -> i >= n') args in
      let pos = at (fst (List.nth now (n' - 1))) in
      let args = List.map snd now in
      let next c =
        if later = [] then result k c else
          let x = temp () in
          Seq(Call(Some x, c), fn (fun k -> k (Loc x)) (Valu Unit) later)
      in
      match known n with
      | Some l when direct l ->
         let c = { fn = Direct (code_name l); args; alloc = `Fun (code_name l); pos } in
         begin
           match t with
           | Valu(Var _ | Glob _) -> next c
           | Valu(Lam l)          -> func (arity l.node) l; next c
           | _                    -> head (fun _ -> next c)
         end
      | Some l               ->
         let f = code_name l in
         head (fun h -> next { fn = Direct f; args = args @ [h]; alloc = `Fun f; pos })
      | None                 ->
         head (fun h -> next { fn = Closure h; args = args @ [h]; alloc = `Yes; pos })
    in
    eval (List.rev args) [] (fun args -> fn (fun k -> term (Bind(None,k)) t) t args)

  and case k c o bs =
    match (k, bs) with
    | (Bind(x,f), _::_::_) ->
       let x = match x with Some x -> x | None -> temp () in
       Join(x, case Result c o bs, f (Loc x))
    | _                    ->
    let bs = List.map (fun (s,y,t) -> (s, y, t, constrs.shape c s)) bs in
    let tagged = constrs.tagged c in
    let branch (s,y,t,shape) =
      let start = if tagged then 1 else 0 in
      let y = vname y and use = used y in
      let t () = term k t in
      if not use then t () else
        match shape with
        | Atoms                        -> Seq(Move(y, Cst CUnit), t ())
        | _ when constrs.merged c s    -> Seq(Move(y, o), t ())
        | Blocks                       -> Seq(Load(y, o, start), t ())
        | Both                         -> Seq(Arg(y, o), t ())
    in
    let tag bs =
      let all s = List.for_all (fun (_,_,_,r) -> r = s) bs in
      if all Atoms then Atoms_tag
      else if tagged then if all Blocks then Blocks_tag else Any_tag
      else
        let (s,_,_,_) = List.find (fun (_,_,_,s) -> s = Blocks) bs in
        Same_tag (index info s)
    in
    let comment s = Printf.sprintf "/* %s */" s in
    let has s = List.exists (fun (_,_,_,r) -> r = s) in
    let rec select bs = match bs with
    | []        -> Abort "unknown constructor"
    | [br]      -> branch br
    | [(c1,_,_,s1) as b1; (c2,_,_,s2) as b2]  ->
       let test = match (s1, s2) with
         | (Atoms , Blocks) -> Atomic o
         | (Blocks, Atoms ) -> Block o
         | _                -> Has_tag(tag bs, o, index info c1, index info c2)
       in
       If([(test, comment c1 ^ at c, branch b1)], comment c2, branch b2)
    | _ when has Atoms bs && has Blocks bs && not (has Both bs) ->
       let (atoms, blocks) = List.partition (fun (_,_,_,s) -> s = Atoms) bs in
       If([(Atomic o, at c, select atoms)], "", select blocks)
    | _         ->
       let fn ((s,_,_,_) as br) = (index info s, comment s, branch br) in
       Switch(tag bs, o, at c, List.map fn bs)
    in
    select bs
  in
  (* Each file is a structure, with a function to compute its fields. *)
  let structs = Buffer.create 1000 in
  let pr = Printf.bprintf in
  (* instructions of the main function, last first *)
  let main = ref [] in
  let do_file (f, defs) =
    file := f;
    let fields = List.filter (fun g -> g.gconst = None) defs in
    let set g =
      let (_, pos) = position (g.gfile, g.gpos, 0) in
      let code = term Return g.gterm in
      let name = Printf.sprintf "init_%s" g.gname in
      let where = Printf.sprintf "%s, %s:%s" g.gname f pos in
      funs := { name; params = []; env = false; where; code; closed = None
              ; lazy_ = NoLz } :: !funs;
      main := `Def(glob_expr g, name) :: !main
    in
    if fields <> [] then
      begin
        let fs = List.map (fun g -> Printf.sprintf "val %s;" g.gname) fields in
        pr structs "/* %s */\nstatic struct {\n%s\n} %s;\n\n" f
          (String.concat "\n" fs) (ascii f);
        main := `File f :: !main
      end;
    List.iter (fun g -> if g.gconst <> None then constant g.gterm else set g) defs
  in
  List.iter do_file files;
  let funs = List.rev !funs in
  let allocates = allocating funs in
  let is_env f = List.exists (fun g -> g.name = f && g.env) funs in
  let parallel = List.exists (fun f -> f.lazy_ = Parallel) funs in
  if llvm then
    let is_used f = match f.closed with
      | Some c -> Hashtbl.mem closures c
      | None   -> false
    in
    let has_hp f = allocates f || is_env f in
    llvm_program allocates has_hp is_used parallel funs (List.rev !main) ch
  else
  let protos = Buffer.create 10000 in
  let codes = Buffer.create 100000 in
  let has_top f = allocates f || is_env f in
  let print f =
    let top = has_top f.name in
    let ps = f.params @ (if f.env then ["env"] else []) in
    let types = List.map (fun _ -> "val") ps @ if top then ["val *"] else [] in
    let args = List.map ((^) "val ") ps @ if top then ["val *top"] else [] in
    let list l = if l = [] then "void" else String.concat ", " l in
    pr protos "static val %s(%s);\n" f.name (list types);
    pr codes "/* %s */\nstatic val %s(%s) {\n" f.where f.name (list args);
    print_code allocates has_top top codes (sink allocates f.code);
    pr codes "}\n\n";
    (* constant closure *)
    match f.closed with
    | Some c when Hashtbl.mem closures c ->
       let name =
         if f.env then f.name else
           begin
             let xs = List.mapi (fun i _ -> Printf.sprintf "x%d" i) f.params in
             pr protos "static val %s_env(%s, val env, val *top) {\nreturn %s(%s);\n}\n"
               f.name (String.concat ", " (List.map ((^) "val ") xs)) f.name
               (String.concat ", " (xs @ if top then ["top"] else []));
             f.name ^ "_env"
           end
       in
       let (size, slots) = if f.lazy_ <> NoLz then (3, ", UNIT, UNIT") else (1, "") in
       pr protos "static val %s_clos[] = { WORD(%d, STATIC), (val)%s%s };\n"
         f.name size name slots
    | _                                  -> ()
  in
  List.iter print funs;
  pr protos "\n";
  let all = Buffer.create 100000 in
  Buffer.add_buffer all structs;
  Buffer.add_buffer all protos;
  Buffer.add_buffer all codes;
  pr all "int main(int argc, char **argv) {\nval *top = pml_init(argv);\n";
  let fn i = match i with
    | `File f       ->
       pr all "/* %s */\nadd_static(&%s, sizeof(%s));\n" f (ascii f) (ascii f)
    | `Def(e, name) ->
       pr all "%s = global(%s(%s));\n" (print_const e) name (if allocates name then "top" else "")
  in
  List.iter fn (List.rev !main);
  pr all "exit(0);\n}\n";
  if parallel then output_string ch "#define PARALLEL\n";
  output_string ch Runtime.code;
  output_string ch "\n/* Program */\n\n";
  indent ch all

(** {5 Main function} *)

let cc = ref "cc -fno-strict-aliasing -pthread"
let use_llvm = ref false
let clang = ref "clang"

(** Compile and link the program [src]. Some calls do not need an entry in the tables of
    the GC, and would not be tail calls with one. This can only be said after the
    optimisations, because these calls may be inlined. *)
let compile_llvm src exe =
  let tmp = Filename.temp_file "pml" "" in
  let q = Filename.quote in
  let file s = tmp ^ s in
  let run fmt =
    Printf.ksprintf (fun cmd ->
      if Sys.command cmd <> 0 then
        (Output.err_msg "This command failed: %s" cmd; exit 1)) fmt
  in
  let first_line cmd =
    let ch = Unix.open_process_in cmd in
    let l = try input_line ch with End_of_file -> "" in
    ignore (Unix.close_process_in ch); l
  in
  let ch = open_out (file ".c") in
  let ic = open_in src in
  if input_line ic = "; PARALLEL" then output_string ch "#define PARALLEL\n";
  close_in ic;
  output_string ch ("#define LLVM\n" ^ Runtime.code); close_out ch;
  run "%s %s -Xclang -disable-llvm-passes -fno-strict-aliasing -fno-pic -pthread \
       -emit-llvm -S %s -o %s" !clang !level (q (file ".c")) (q (file "0.ll"));
  (* otherwise they cannot be inlined in the functions of the program *)
  run "sed -E 's/ \"(target-cpu|target-features|tune-cpu)\"=\"[^\"]*\"//g' %s > %s"
    (q (file "0.ll")) (q (file ".ll"));
  run "llvm-link -suppress-warnings %s %s -o %s" (q (file ".ll")) (q src) (q (file "1.bc"));
  run "opt -passes='internalize,default<%s>' -internalize-public-api-list=main \
       -vectorize-slp=false -vectorize-loops=false -S %s -o %s"
    (String.sub !level 1 (String.length !level - 1)) (q (file "1.bc")) (q (file "2.ll"));
  let ic = open_in (file "2.ll") in
  let ch = open_out (file "3.ll") in
  let contains l s =
    let n = String.length s in
    let rec fn i = i + n <= String.length l && (String.sub l i n = s || fn (i + 1)) in
    fn 0
  in
  begin
    try while true do
      let l = input_line ic in
      let l =
        if contains l " musttail call " then
          let i = String.rindex l ')' + 1 in
          String.sub l 0 i ^ " \"gc-leaf-function\""
          ^ String.sub l i (String.length l - i)
        else l
      in
      output_string ch l; output_char ch '\n'
    done with End_of_file -> close_in ic; close_out ch
  end;
  run "opt -passes='rewrite-statepoints-for-gc,function(early-cse,simplifycfg)' %s -o %s"
    (q (file "3.ll")) (q (file "4.bc"));
  (* the GC needs the frame pointer to find the return addresses *)
  let frames = if first_line "uname -m" = "x86_64" then "" else "--frame-pointer=all" in
  run "llc %s -relocation-model=static %s -filetype=obj %s -o %s" !level frames
    (q (file "4.bc")) (q (file ".o"));
  run "%s -no-pie -pthread %s -o %s" !clang (q (file ".o")) (q exe);
  List.iter (fun s -> Sys.remove (file s))
    [""; ".c"; "0.ll"; ".ll"; "1.bc"; "2.ll"; "3.ll"; "4.bc"; ".o"]

let compile : Flow_abs.edges -> unit = fun edges ->
  match !output with
  | None    -> ()
  | Some fn ->
  let terms = Hashtbl.create 101 in
  let def d =
    let id = Live.value_id d in
    try Hashtbl.find terms id with Not_found ->
      let t = Erase.term_erasure d.value_orig in
      Hashtbl.add terms id t; t
  in
  let root d = TValu(VVdef(d)) in
  let roots_t = List.rev_map root !roots in
  (* we only use the edges of accessible definitions *)
  let rec fixpoint ids =
    let fn ((name,_) as id, _) = name = "" || Hashtbl.mem ids id in
    let users = Flow.users (List.concat_map snd (List.filter fn edges)) in
    let live = Live.compute users def roots_t in
    if Hashtbl.length live.defs > Hashtbl.length ids then fixpoint live.defs
    else (users, live)
  in
  let (users, live) = fixpoint (Hashtbl.create 11) in
  let layout = Layout.compute (Live.links users live) in
  Layout.log layout;
  let users k = List.filter (Hashtbl.mem live.nodes) (users k) in
  let tbl () = Hashtbl.create 1001 in
  let info = { live; layout; users; terms = def; globs = tbl (); defs = ref []
             ; file = ref ""; name = ref ""; deps = tbl ()
             ; lams = tbl (); apps = tbl (); cons = tbl () } in
  List.iter (fun d -> ignore (glob info d)) (List.rev !roots);
  let to_file llvm fn =
    let ch = open_out fn in
    print llvm info ch; close_out ch
  in
  if Filename.check_suffix fn ".c" then to_file false fn
  else if Filename.check_suffix fn ".ll" then to_file true fn
  else if !use_llvm then
    begin
      let tmp = Filename.temp_file "pml" ".ll" in
      to_file true tmp; compile_llvm tmp fn; Sys.remove tmp
    end
  else
    begin
      let tmp = Filename.temp_file "pml" ".c" in
      to_file false tmp;
      let cmd = Printf.sprintf "%s %s -o %s %s" !cc !level (Filename.quote fn)
                  (Filename.quote tmp) in
      let r = Sys.command cmd in
      if r = 0 then Sys.remove tmp else
        (Output.err_msg "The C compiler failed on %s." tmp; exit 1)
    end

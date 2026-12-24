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
  | Has_tag of tag * op * int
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
  | Atomic o | Block o | Has_tag(_,o,_) | Done o | Taken o -> o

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
  (* number of words allocated without any call *)
  let rec run c = match c with
    | Seq(Alloc(_,n,_,_,_),c)               -> n + 1 + run c
    | Seq((Call _ | Lazy _ | Print _),_)    -> 0
    | Seq(_,c)                              -> run c
    | _                                     -> 0
  in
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
      | Has_tag(t,o,n) -> Printf.sprintf "%s == %d" (tag t o) n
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

(** {5 From terms to low level code} *)

(** What to do with the result of a term. *)
type cont =
  | Return
  | Result                                 (** of a [Join] *)
  | Bind of string option * (op -> code)   (** possible name of the variable *)

let to_c : info -> out_channel -> unit = fun info ch ->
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
    let all s = List.for_all (fun (_,_,_,r) -> r = s) bs in
    let tag () =
      if all Atoms then Atoms_tag
      else if tagged then if all Blocks then Blocks_tag else Any_tag
      else
        let (s,_,_,_) = List.find (fun (_,_,_,s) -> s = Blocks) bs in
        Same_tag (index info s)
    in
    let comment s = Printf.sprintf "/* %s */" s in
    match bs with
    | []        -> Abort "unknown constructor"
    | [br]      -> branch br
    | [(c1,_,_,s1) as b1; (c2,_,_,s2) as b2]  ->
       let test = match (s1, s2) with
         | (Atoms , Blocks) -> Atomic o
         | (Blocks, Atoms ) -> Block o
         | _                -> Has_tag(tag (), o, index info c1)
       in
       If([(test, comment c1 ^ at c, branch b1)], comment c2, branch b2)
    | _         ->
       let fn ((s,_,_,_) as br) = (index info s, comment s, branch br) in
       Switch(tag (), o, at c, List.map fn bs)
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
  let protos = Buffer.create 10000 in
  let codes = Buffer.create 100000 in
  let envs = List.filter (fun f -> f.env) funs in
  let has_top f = allocates f || List.exists (fun g -> g.name = f) envs in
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
  if List.exists (fun f -> f.lazy_ = Parallel) funs then
    output_string ch "#define PARALLEL\n";
  output_string ch Runtime.code;
  output_string ch "\n/* Program */\n\n";
  indent ch all

(** {5 Main function} *)

let cc = ref "cc -O2 -fno-strict-aliasing -pthread"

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
  let to_file fn =
    let ch = open_out fn in
    to_c info ch; close_out ch
  in
  if Filename.check_suffix fn ".c" then to_file fn else
    begin
      let tmp = Filename.temp_file "pml" ".c" in
      to_file tmp;
      let cmd = Printf.sprintf "%s -o %s %s" !cc (Filename.quote fn)
                  (Filename.quote tmp) in
      let r = Sys.command cmd in
      if r = 0 then Sys.remove tmp else
        (Output.err_msg "The C compiler failed on %s." tmp; exit 1)
    end
